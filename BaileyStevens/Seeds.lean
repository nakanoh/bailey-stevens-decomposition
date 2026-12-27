module

public import BaileyStevens.Checker

@[expose] public section

namespace TightHamiltonDecomposition

/-- All orders use zero-based vertex labels, as supplied. -/
structure Seed where
  p : ℕ
  units : List ℕ
  orders : List (List ℕ)

def Seed.count (s : Seed) : ℕ := s.units.length * s.p * s.orders.length

/-- For one block, only vertices strictly below p move. For several blocks the
same affine permutation acts on the residues in each of those blocks. -/
def act (p blocks u shift x : ℕ) : ℕ :=
  if x < p then (u * x + shift) % p
  else if x < blocks * p then x / p * p + (u * (x % p) + shift) % p
  else x

/-- Enumerate triples in the order (unit, shift, base order), with base order fastest. -/
def Seed.table (s : Seed) (blocks : ℕ) (j i : ℕ) : ℕ :=
  let a := j / s.orders.length
  let u := s.units.getD (a / s.p) 0
  let x := (s.orders.getD (j % s.orders.length) []).getD i 0
  act s.p blocks u (a % s.p) x

def seed_7_3 : Seed := ⟨5, [1], [
  [0, 1, 2, 4, 6, 3, 5]]⟩

def seed_8_3 : Seed := ⟨1, [1], [
  [0, 4, 2, 3, 7, 1, 6, 5],
  [0, 3, 6, 4, 2, 1, 5, 7],
  [0, 2, 1, 3, 4, 5, 7, 6],
  [0, 3, 5, 7, 2, 1, 6, 4],
  [0, 1, 6, 3, 7, 4, 2, 5],
  [0, 1, 3, 5, 2, 6, 7, 4],
  [0, 2, 3, 6, 5, 4, 1, 7]]⟩

def seed_9_4 : Seed := ⟨7, [1], [
  [0, 4, 5, 2, 8, 3, 6, 1, 7],
  [0, 1, 4, 3, 5, 6, 7, 8, 2]]⟩

def seed_10_3 : Seed := ⟨2, [1], [
  [0, 2, 8, 7, 5, 9, 3, 4, 1, 6],
  [0, 3, 4, 2, 9, 5, 6, 1, 8, 7],
  [0, 1, 3, 5, 7, 2, 6, 8, 9, 4],
  [0, 4, 5, 7, 1, 6, 3, 2, 9, 8],
  [0, 3, 8, 7, 6, 5, 2, 4, 1, 9],
  [0, 2, 9, 7, 1, 4, 8, 5, 6, 3]]⟩

def seed_10_4 : Seed := ⟨7, [1], [
  [0, 1, 4, 2, 8, 6, 5, 3, 7, 9],
  [0, 4, 2, 5, 6, 3, 9, 8, 1, 7],
  [0, 5, 6, 1, 9, 3, 2, 8, 4, 7]]⟩

def seed_11_3 : Seed := ⟨5, [1], [
  [0, 2, 7, 5, 1, 3, 10, 9, 8, 4, 6],
  [0, 1, 5, 10, 2, 9, 8, 7, 4, 3, 6],
  [0, 1, 2, 4, 7, 6, 9, 3, 8, 5, 10]]⟩

def seed_11_4 : Seed := ⟨5, [1], [
  [0, 2, 9, 3, 6, 10, 7, 1, 5, 4, 8],
  [0, 1, 3, 6, 4, 2, 9, 7, 5, 8, 10],
  [0, 1, 10, 5, 6, 3, 7, 8, 2, 4, 9],
  [0, 1, 2, 3, 9, 5, 4, 8, 6, 10, 7],
  [0, 1, 5, 4, 10, 2, 7, 9, 3, 6, 8],
  [0, 2, 9, 5, 8, 3, 7, 4, 6, 1, 10]]⟩

def seed_11_5 : Seed := ⟨7, [1], [
  [0, 1, 8, 5, 3, 10, 2, 6, 9, 4, 7],
  [0, 6, 8, 9, 2, 4, 3, 1, 10, 5, 7],
  [0, 6, 2, 5, 8, 4, 10, 3, 9, 1, 7],
  [0, 1, 3, 2, 4, 6, 9, 5, 10, 7, 8],
  [0, 7, 3, 10, 4, 6, 2, 1, 5, 8, 9],
  [0, 1, 3, 4, 9, 6, 10, 8, 2, 5, 7]]⟩

def seed_12_5 : Seed := ⟨11, [1], [
  [0, 3, 2, 7, 9, 10, 4, 8, 6, 1, 5, 11],
  [0, 3, 10, 7, 4, 9, 6, 1, 5, 8, 2, 11],
  [0, 2, 7, 5, 4, 6, 3, 9, 10, 1, 8, 11],
  [0, 6, 2, 7, 5, 3, 8, 4, 9, 10, 1, 11],
  [0, 3, 10, 8, 6, 5, 7, 1, 2, 9, 4, 11],
  [0, 2, 4, 7, 3, 9, 6, 10, 8, 1, 5, 11]]⟩

def seed_12_6 : Seed := ⟨11, [1], [
  [0, 2, 6, 7, 9, 1, 5, 4, 8, 3, 10, 11],
  [0, 4, 9, 10, 8, 6, 7, 3, 1, 2, 5, 11],
  [0, 2, 1, 3, 10, 5, 7, 9, 4, 8, 6, 11],
  [0, 4, 6, 3, 7, 10, 5, 8, 2, 9, 1, 11],
  [0, 4, 2, 7, 3, 6, 9, 1, 10, 5, 8, 11],
  [0, 1, 8, 2, 7, 5, 4, 9, 10, 6, 3, 11],
  [0, 2, 8, 9, 6, 7, 3, 1, 4, 10, 5, 11]]⟩

def seed_13_3 : Seed := ⟨11, [1], [
  [0, 3, 1, 8, 7, 9, 10, 2, 11, 6, 12, 4, 5],
  [0, 9, 11, 4, 5, 10, 2, 12, 8, 1, 6, 3, 7]]⟩

def seed_13_4 : Seed := ⟨11, [1, 3, 9, 5, 4], [
  [11, 0, 1, 2, 3, 6, 9, 5, 8, 7, 12, 10, 4]]⟩

end TightHamiltonDecomposition
