#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ITPEVAL_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
# shellcheck source=../../bin/common.sh
source "${ITPEVAL_ROOT}/bin/common.sh"

PREFIX="$(itpeval_prefix)"

ISABELLE_VERSION="${ITPEVAL_ISABELLE_VERSION:-Isabelle2024}"
BASE_URL="${ITPEVAL_ISABELLE_BASE_URL:-https://isabelle.in.tum.de/website-${ISABELLE_VERSION}/dist}"

platform="$(uname -s)"
arch="$(uname -m)"
if [[ -n "${ITPEVAL_ISABELLE_TARBALL:-}" ]]; then
  TARBALL="${ITPEVAL_ISABELLE_TARBALL}"
elif [[ "${platform}" == "Darwin" ]]; then
  # Isabelle ships a universal macOS build (no separate arm64 tarball)
  TARBALL="${ISABELLE_VERSION}_macos.tar.gz"
else
  TARBALL="${ISABELLE_VERSION}_linux.tar.gz"
fi

INSTALL_ROOT="${PREFIX}/isabelle"
DIST_DIR="${INSTALL_ROOT}/dist"
BIN_DIR="${INSTALL_ROOT}/bin"
WRAPPER="${BIN_DIR}/isabelle"
PREFIX_BIN="${PREFIX}/bin"
ISABELLE_HOME="${DIST_DIR}/${ISABELLE_VERSION}"

# The official Isabelle2024 Docker image copies the original Linux archive
# in its own layer before unpacking it. Check both digests before caching it.
recover_isabelle2024_archive() (
  local url="$1" archive_sha="$2"
  local layer_sha=ce2477fad15c4ec53dc5704aa49fbdf74de5c2d7599024486ed2700973bd7159
  local cache_path stage token
  cache_path="$(itpeval_download_cache_path "$url" "$archive_sha")" || return
  stage="$(mktemp -d "$(dirname "$cache_path")/.isabelle2024.XXXXXX")" || return
  trap 'rm -rf -- "$stage"' EXIT
  log "Recovering the checksummed Isabelle2024 archive from the official Docker image"
  token="$(curl -fsS --connect-timeout 15 --max-time 45 --get \
    --data-urlencode service=registry.docker.io \
    --data-urlencode scope=repository:makarius/isabelle:pull \
    https://auth.docker.io/token | python3 -c 'import json,sys; print(json.load(sys.stdin)["token"])')" || return
  printf 'header = "Authorization: Bearer %s"\n' "$token" |
    curl --config - -fsSL --connect-timeout 20 --max-time 900 --retry 2 \
      "https://registry-1.docker.io/v2/makarius/isabelle/blobs/sha256:$layer_sha" \
      -o "$stage/layer.tar.gz" || return
  verify_sha256 "$stage/layer.tar.gz" "$layer_sha" || return
  tar -xOzf "$stage/layer.tar.gz" home/isabelle/Isabelle.tar.gz > "$stage/archive.tar.gz" || return
  verify_sha256 "$stage/archive.tar.gz" "$archive_sha" || return
  mv -f -- "$stage/archive.tar.gz" "$cache_path" || return
  printf '%s\n' "$cache_path"
)

mkdir -p "${DIST_DIR}" "${BIN_DIR}"
mkdir -p "${PREFIX_BIN}"

if [[ ! -x "${ISABELLE_HOME}/bin/isabelle" ]]; then
  isabelle_sha="${ITPEVAL_ISABELLE_SHA256:-}"
  archive_url="${BASE_URL}/${TARBALL}"
  if ! tarball_path="$(download_cached "$archive_url" "$isabelle_sha")"; then
    # Fallbacks serve the managed Linux release pins. Explicit sources keep
    # their normal failure behavior.
    if [[ "$platform" != Linux || "$arch" != x86_64 || -z "$isabelle_sha" ||
          -n "${ITPEVAL_ISABELLE_BASE_URL:-}" || -n "${ITPEVAL_ISABELLE_TARBALL:-}" ]]; then
      exit 1
    fi
    case "$ISABELLE_VERSION" in
      Isabelle2024) tarball_path="$(recover_isabelle2024_archive "$archive_url" "$isabelle_sha")" ;;
      Isabelle2026)
        tarball_path="$(download_cached "https://mirror.clarkson.edu/isabelle/dist/$TARBALL" "$isabelle_sha")"
        ;;
      *) exit 1 ;;
    esac
  fi
  staging_dir="$(mktemp -d "${DIST_DIR}/.extract.XXXXXX")"
  trap 'rm -rf -- "$staging_dir"' EXIT
  run tar -xzf "${tarball_path}" -C "${staging_dir}"
  [[ -x "${staging_dir}/${ISABELLE_VERSION}/bin/isabelle" ]] ||
    fail "archive does not contain ${ISABELLE_VERSION}/bin/isabelle"
  if [[ -e "${ISABELLE_HOME}" && ! -x "${ISABELLE_HOME}/bin/isabelle" ]]; then
    run mv "${ISABELLE_HOME}" "${staging_dir}/incomplete"
  fi
  if [[ ! -x "${ISABELLE_HOME}/bin/isabelle" ]]; then
    run mv "${staging_dir}/${ISABELLE_VERSION}" "${DIST_DIR}/" ||
      [[ -x "${ISABELLE_HOME}/bin/isabelle" ]]
  fi
fi

if [[ ! -x "${ISABELLE_HOME}/bin/isabelle" ]]; then
  fail "failed to locate Isabelle distribution under ${DIST_DIR}"
fi

cat > "${WRAPPER}" <<EOF
#!/usr/bin/env bash
set -euo pipefail
exec "${ISABELLE_HOME}/bin/isabelle" "\$@"
EOF
chmod +x "${WRAPPER}"
ln -sf "${WRAPPER}" "${PREFIX_BIN}/isabelle"

log "Isabelle installed at ${INSTALL_ROOT}"
log "Wrapper: ${WRAPPER}"
