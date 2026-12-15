import Rule30.TwoSixLimit

/-!
Three raw cells carry the same binary digit for all modes. Repeating
a 15-site template around those cells performs one of two radix
conversions, or retains the digit. A conversion takes seven ticks,
even when the digit is part of an arbitrarily long input.
-/
namespace Rule30.Two.Six.Tile

def forward := 29736
def backward := 2322
def keep := 5168

def pad (p : Nat) (i : Int) := p.testBit (i%15).toNat

def field (p d : Nat) (i : Int) :=
  if i=9 then d.testBit 0 else if i=2 then d.testBit 1 else
    if i=0 then d.testBit 2 else pad p i

def Fits (x : Row) (o : Int) (p d : Nat) :=
  ∀ i : Int, 0≤i → i<15 → x (o+i)=field p d i

def raw (x : Row) (l m h : Int) :=
  (x l).toNat+2*(x m).toNat+4*(x h).toNat

def bit (x : Row) (o : Int) := (x (o+4)).toNat
def trit (x : Row) (o : Int) := (x (o+7)).toNat+2*(x (o+6)).toNat
def join (x : Row) (o : Int) := raw x (o+16) (o+14) (o+15)
def same (x : Row) (o : Int) := raw x (o+6) (o+2) (o+3)

variable {x : Row} {o : Int} {p d : Nat}

/-- Comparing two cones with an arbitrary translation. -/
theorem cone (x y : Row) (o i : Int) (t : Nat)
    (h : ∀ j : Int, i-t≤j → j≤i+t → x (o+j)=y j) :
    run x t (o+i)=run y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,
      show o+i-1=o+(i-1) by omega,show o+i+1=o+(i+1) by omega,
      ih (i-1) (fun j l r => h j (by omega) (by omega)),
      ih i (fun j l r => h j (by omega) (by omega)),
      ih (i+1) (fun j l r => h j (by omega) (by omega))]

theorem Fits.read (h : Fits x o p d) (v : d<6) :
    raw x (o+9) (o+2) (o+0)=d := by
  rw [raw,h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide)]
  exact (show ∀ d : Fin 6, raw (field 0 d.val) 9 2 0=d.val by decide +kernel) ⟨d,v⟩

theorem separate (p d e : Nat) (i : Int) (u : i≠9) (v : i≠2) (w : i≠0) :
    field p d i=field p e i := by simp [field,u,v,w]

theorem Fits.low {a : Nat} (h : Fits x o p d) (z : Fits x (o-15) p a)
    (i : Int) (l : -5≤i) (r : i≤14) : x (o+i)=field p d i := by
  by_cases hi : 0≤i
  · exact h i hi (by omega)
  rw [show o+i=o-15+(i+15) by omega,z _ (by omega) (by omega)]
  simp [field,pad,show i+15≠9 by omega,show i+15≠2 by omega,show i+15≠0 by omega,
    show i≠9 by omega,show i≠2 by omega,show i≠0 by omega]

private theorem split_table (d : Fin 6) :
    let x := field forward d.val
    bit (run x 7) 0=d.val/3 ∧ trit (run x 7) 0=d.val%3 ∧
    run x 1 10=decide (d.val%2=0) ∧ run x 6 5=decide (d.val%3=0) := by
  decide +revert +kernel

private theorem keep_table (d : Fin 6) : same (run (field keep d.val) 7) 0=d.val := by
  decide +revert +kernel

theorem split {a : Nat} (h : Fits x o forward d) (z : Fits x (o-15) forward a)
    (v : d<6) : bit (run x 7) o=d/3 ∧ trit (run x 7) o=d%3 := by
  have f (i : Int) (l : 2≤i) (r : i≤7) := cone x (field forward d) o i 7
    (fun j u b => h.low z j (by omega) (by omega))
  obtain ⟨u,w,_⟩ := split_table ⟨d,v⟩
  rw [bit,trit,f 4 (by decide) (by decide),f 7 (by decide) (by decide),f 6 (by decide) (by decide)]
  exact ⟨u,w⟩

theorem test {a : Nat} (h : Fits x o forward d) (z : Fits x (o-15) forward a)
    (v : d<6) :
    run x 1 (o+10)=decide (d%2=0) ∧ run x 6 (o+5)=decide (d%3=0) := by
  rw [cone x (field forward d) o 10 1 (fun j u b => h.low z j (by omega) (by omega)),
      cone x (field forward d) o 5 6 (fun j u b => h.low z j (by omega) (by omega))]
  exact (split_table ⟨d,v⟩).2.2

theorem retain {a : Nat} (h : Fits x o keep d) (z : Fits x (o-15) keep a)
    (v : d<6) : same (run x 7) o=d := by
  have f (i : Int) (l : 2≤i) (r : i≤7) := cone x (field keep d) o i 7
    (fun j u b => h.low z j (by omega) (by omega))
  rw [same,raw,f 6 (by decide) (by decide),f 2 (by decide) (by decide),f 3 (by decide) (by decide)]
  exact keep_table ⟨d,v⟩

end Rule30.Two.Six.Tile
