source_file() {
  file=YangMills/"$1".lean
  if [ -n "$src" ]; then
    source_dir=$src
    expected=$2
  else
    source_dir=yang-mills/statement/wilson
    expected=$(awk -v path="$file" '$1 == path { print $2 }' "$source_dir/sources.tsv")
  fi
  cp "$source_dir/$file" "$work/$file"
  [ "$(git hash-object --no-filters "$work/$file")" = "$expected" ] || {
    echo "Unexpected source for $source_dir/$file" >&2
    exit 1
  }
}
