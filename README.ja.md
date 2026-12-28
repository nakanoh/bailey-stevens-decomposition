# Bailey–Stevens 予想の有限例と tight Hamilton 閉路分解

Lean 4.36.0 と Mathlib v4.36.0 で、提示された **12組すべての分解の存在**を証明しました。
さらに、`5 ≤ n ≤ 12` かつ `2 ≤ k ≤ n − 2` の全44組について、27組の存在と17組の非存在を証明しました。
この44組には、提示された12組のうち10組が含まれます。両者を合わせると46組です。

**すべての許容される有限の n, k を対象とする一般の Bailey–Stevens 予想は未解決です。**
本プロジェクトが証明したのは、上記の具体例、範囲を限定した同値命題、および一般の必要条件と補集合に関する定理です。
[Fan–Lu のプレプリント](https://arxiv.org/abs/2612.36882) は、固定した k に対して十分大きな n を対象としています。
ここでの証明はその結果を使いません。個々の構成の新規性や数学上の初解決は主張しません。

## 重点例 (13, 4)

単一の巡回順序 `[11,0,1,2,3,6,9,5,8,7,12,10,4]` を使います。
頂点 11 と 12 を固定し、0 から 10 には 11 を法とするアフィン変換を適用します。
乗数は `[1,3,9,5,4]`、シフトは 0 から 10 です。5通りの乗数と11通りのシフトから55閉路が得られます。
各閉路には13個の開始位置があるため、窓の総数は 55 × 13 = 715 です。

| 定理名 | 証明した内容 |
| --- | --- |
| `decomposition_13_4` | 指定した55閉路の各巡回順序が全単射で、どの4元部分集合も閉路と開始位置のただ1組に現れます。 |
| `coverage_13_4` | 閉路数は55で、辺の像が全4元部分集合に等しく、その濃度が715です。 |
| `exists_13_4` | 元の予想の左辺と定義上同じ存在命題が成立します。 |

[55閉路の一覧](data/cycles_13_4.csv) と [715辺の逆引き表](data/coverage_13_4.csv) を収録しました。
逆引き表で昇順の4頂点を探すと、対応する閉路番号、開始位置、乗数、シフトが分かります。
たとえば {0, 1, 2, 4} は閉路17の開始位置3に現れ、乗数は3、シフトは6です。
CSV を元のシードから照合するには `python3 scripts/edge_index.py` を実行してください。

全定理の名前空間は `TightHamiltonDecomposition` です。以下のように参照できます。

```lean
import BaileyStevens
open TightHamiltonDecomposition

#check decomposition_13_4
#check coverage_13_4
#check exists_13_4
#check bailey_stevens_5_12
#print axioms TightHamiltonDecomposition.exists_13_4
```

## 提示されたシードと作用の検算

列挙された12レコードの `p`、乗数、順序、並び順を [data/seeds.json](data/seeds.json) と
[Seeds.lean](BaileyStevens/Seeds.lean) に保存しています。
9組では指定の作用をそのまま使います。3組では、最初の p 頂点だけを動かすと固定された辺が重複します。
この3組ではシードを保ち、長さ p の連続する完全な各ブロックを同時に動かします。

表の「指定作用」は元の規則で生成した相異なる辺数です。「証明済み」は Lean で分解を証明した辺数です。
最後の列は証明に使ったブロック数です。p = 1 の場合は恒等変換です。

| (n, k) | p | 基本順序数 | 閉路数 | 指定作用 | 証明済み | ブロック数 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (7, 3) | 5 | 1 | 5 | 35 | 35/35 | 1 |
| (8, 3) | 1 | 7 | 7 | 56 | 56/56 | 1 |
| (9, 4) | 7 | 2 | 14 | 126 | 126/126 | 1 |
| (10, 3) | 2 | 6 | 12 | **78** | 120/120 | **5** |
| (10, 4) | 7 | 3 | 21 | 210 | 210/210 | 1 |
| (11, 3) | 5 | 3 | 15 | **99** | 165/165 | **2** |
| (11, 4) | 5 | 6 | 30 | **253** | 330/330 | **2** |
| (11, 5) | 7 | 6 | 42 | 462 | 462/462 | 1 |
| (12, 5) | 11 | 6 | 66 | 792 | 792/792 | 1 |
| (12, 6) | 11 | 7 | 77 | 924 | 924/924 | 1 |
| (13, 3) | 11 | 2 | 22 | 286 | 286/286 | 1 |
| (13, 4) | 11 | 1 | 55 | 715 | 715/715 | 1 |

合計366閉路、4,221辺です。各例の中で重複も欠落もありません。
シードを補正したり、追加の巡回順序で欠落を埋めたりする操作は行っていません。

### 元の作用で生じる重複

閉路番号は乗数、シフト、基本順序の順で、基本順序が最も速く変わります。番号はすべて0始まりです。
[Collisions.lean](BaileyStevens/Collisions.lean) は、以下の同じ辺が異なる位置に現れることから、
指定の作用で得た各閉路族が分解条件に反することを証明します。

| (n, k) | 重複する辺 | (閉路, 開始位置) の例 | 指定作用で欠落する辺数 |
| --- | --- | --- | ---: |
| (10, 3) | {2, 7, 8} | (0, 1) と (6, 1) | 42 |
| (11, 3) | {8, 9, 10} | (0, 6) と (3, 6) | 66 |
| (11, 4) | {5, 7, 8, 9} | (1, 7) と (7, 7) | 77 |

たとえば (10, 3) の第1順序では、開始位置1の窓が 2, 8, 7 です。いずれも 2 以上なので指定のシフトで固定されます。
このためシフトが 0 と 1 のときに同じ辺が現れます。表の欠落数と指定作用の相異なる辺数は Python による独立列挙の結果です。
Lean の否定定理 `single_block_fails_n_k` は各閉路族について具体的な重複を証明します。

### 証明に使った作用

ブロック数を B とします。頂点 x を x = bp + r、0 ≤ r < p と書きます。
b < B なら変換後の頂点を bp + ((ur + s) mod p) とし、残りは固定します。
B = 1 で指定の式と一致します。3組の変更例では、(10, 3) で5個の2頂点ブロック、
(11, 3) と (11, 4) で2個の5頂点ブロックに同じシフトを適用します。後者の頂点10は固定です。

## 形式化した命題

基準は google-deepmind/formal-conjectures の
[固定コミットの TightHamiltonDecomposition.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/TightHamiltonDecomposition.lean) です。
元ファイルの Git blob は `1eb5aa0bc48a475207331cb365f63f316a87b678` です。
[Definitions.lean](BaileyStevens/Definitions.lean) は名前空間、`tightEdge` と
`IsTightHamiltonDecomposition` の定義本文をそのまま収録しています。必要な Mathlib モジュールを直接 import し、
上流のテスト宣言や一般予想の宣言を取り込まずに独立してビルドできます。
同名の定義を含むため、上流ファイルとの同時 import は想定していません。

1. [Checker.lean](BaileyStevens/Checker.lean) の `distinct_spec` は、走査中のビット集合により同じ値を2回受理しないことを証明します。各行について全単射を確認します。
2. `mask_spec` は、窓のビットが立っていることと、対応頂点が元の `tightEdge` に含まれることの同値を証明します。`index_spec` は閉路番号と開始位置を1つの番号から復元します。
3. `check_sound` は、異なる位置の窓が同じ辺なら同じビットマスクになることを使い、受理された閉路族に対する辺の単射性を示します。
4. [Counting.lean](BaileyStevens/Counting.lean) の `of_injective` は、各窓の濃度が k で、窓の総数が n 個から k 個を選ぶ方法の数と一致することから全射性を導きます。各辺の出現回数がちょうど1であることを元のフィルターの濃度で証明します。
5. [Instances.lean](BaileyStevens/Instances.lean) で各具体例を `decide +kernel` により検算します。証明は外部プログラムの出力を前提にしません。

## 5 から 12 までの完全判定

[Classification.lean](BaileyStevens/Classification.lean) の `bailey_stevens_5_12` は、
元の予想に上限 `n ≤ 12` を加えた同値命題です。`exists_n_k` と `impossible_n_k` で各組も個別に参照できます。

| n | 分解が存在する k | 分解が存在しない k |
| ---: | --- | --- |
| 5 | 2, 3 | なし |
| 6 | なし | 2, 3, 4 |
| 7 | 2, 3, 4, 5 | なし |
| 8 | 3, 5 | 2, 4, 6 |
| 9 | 2, 4, 5, 7 | 3, 6 |
| 10 | 3, 4, 6, 7 | 2, 5, 8 |
| 11 | 2, 3, 4, 5, 6, 7, 8, 9 | なし |
| 12 | 5, 6, 7 | 2, 3, 4, 8, 9, 10 |

`cycle_count` は任意の分解で m × n = n.choose k が成立することを示します。したがって割り切れない17組では分解が存在しません。
存在する側では、奇数位数の k = 2 に4個の具体的なジグザグ順序の構成を使います。
[Complement.lean](BaileyStevens/Complement.lean) では、長さ n − k の窓の直後に続く長さ k の窓がその補集合になることを証明します。
これによって同じ巡回順序を相補的な一様度にも使えます。

## 再検証

Lean のツールチェーン管理に elan、検算に Python 3.9 以上の標準ライブラリを使います。
プロジェクトのルートで実行してください。

```sh
sha256sum --check --strict SHA256SUMS
python3 scripts/check_tree.py
ulimit -s 65536
lake exe cache get Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.EquivFin Mathlib.Data.List.FinRange Mathlib.Data.Nat.ModEq
python3 scripts/audit.py
env -u COMPARATOR_BWRAP lake comparator
```

最後のコマンドは Linux 上で bubblewrap を使う標準サンドボックスを前提とします。
現在の監査対象はライブラリの83定理と [Solution.lean](Solution.lean) の3定理です。
全12モジュールを個別に再検証し、比較用の [Challenge.lean](Challenge.lean) だけに証明の空欄を設けています。
下記の検証ログは比較用の3定理を追加する前の記録です。現在の検証ログは各 CI 実行の `lean-verification` に保存されます。

監査は警告をエラー扱いにしたビルド、定義とシードの照合、独立列挙、禁止トークンの検査、
[Audit.lean](Audit.lean) の公開定理ごとの依存公理確認、各モジュールのカーネル再生を実行します。
CI の構成は [.github/workflows/ci.yml](.github/workflows/ci.yml) にあります。
[検証ログ](audit_log.txt) はプロジェクト自身のビルド成果物がない状態から取得しました。
依存関係にはローカルキャッシュを使用し、Mathlib v4.36.0 の
`Mathlib/**/*.lean`、`Mathlib.lean`、`lakefile.lean`、`lake-manifest.json`、`lean-toolchain` を公式配布物と照合しました。
ローカル固有のパス設定やビルドキャッシュは ZIP に含めていません。

公開定理83件のうち、79件は `propext`、`Classical.choice`、`Quot.sound` の3公理に依存し、4件はその一部に依存します。
追加の公理はありません。
`leanchecker` の通常の検査はモジュールのインポート環境を再構成し、新規宣言を再生します。
一括並列検査の実行時にプロセスが異常終了したため、標準の監査では証明を含む各モジュールを独立したプロセスで順に検査します。
ルートファイルは2個の import のみであることも検査します。
追加検査として、`edge_support` と `coverage_13_4` の追加前の81定理版では、空の環境からの `leanchecker --fresh` も通過しました。
納品版83定理に対するログはモジュールごとの再生結果です。
依存ライブラリを含めて空の環境から再生する場合は `python3 scripts/audit.py --fresh` を使用できます。

## ライセンス

[Apache License 2.0](LICENSE)。上流の定義に関する著作権表示は [Definitions.lean](BaileyStevens/Definitions.lean) に保持しています。
