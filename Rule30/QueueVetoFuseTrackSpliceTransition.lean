import Rule30.QueueVetoFuseTrackSplice

/-! One certified transition has a known western half and a
variable-width eastern prefix. Its shift is D−1 physical sites
west, allowing a one-site advance to the east. -/
namespace Rule30.QueueVeto.FuseTrack.Splice
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

structure Tile where
  p : Int
  n : Nat
  u : Nat
  D : Nat
  extra : Nat
  credit : Nat
  to : Nat

def unpack (v : Nat) : Tile :=
  let n := (v >>> 8)%256
  ⟨↑(v%256),n,(v >>> 43)%2^n,(v >>> 16)%32,
   v >>> (43+n),(v >>> 21)%512,(v >>> 30)%8192⟩

def out (a : Tile) := pack (cover (a.p-31)) 31 a.u
def pre (a b : Tile) :=
  pack (cover (a.p-71)) (33-a.D) (pack b.u b.n a.extra)

def Valid (a b : Tile) :=
  let n := 28+a.n
  let y := out a
  let x := pre a b
  0<a.n ∧ a.u.testBit 0≠bit a.p ∧
  a.D≤31 ∧ b.p%143=(a.p-38-↑a.D)%143 ∧ 33-a.D+b.n≤n+1 ∧
  29+b.credit≤3*a.D+a.credit ∧
  (y.testBit n=false ∧ y.testBit (n+1)=true ∧ y.testBit (n+2)=false) ∧
  x.testBit n=true ∧ drive x%2^n=y%2^n

instance (a b : Tile) : Decidable (Valid a b) := by unfold Valid;infer_instance

def Fits (x : Row) (r : Int) (a : Tile) :=
  Base x r a.p ∧ Match x r a.n a.u

variable {x : Row} {r : Int} {a b : Tile}

theorem Fits.full (f : Fits x r a) :
    Match x (r-32+1) (28+a.n+3) (out a) := by
  intro i l
  rw [out]
  by_cases w : i<31
  · rw [left w,read _ _ (by omega),f.1 _ (by omega)]
    congr 1;omega
  rw [right (by omega),show r-32+1+↑i=r+↑(i-31:Nat) by omega]
  exact f.2 _ (by omega)

theorem Fits.previous (f : Fits (step x) r a) (g : Valid a b) :
    Fits x (r+1-↑a.D) b := by
  obtain ⟨_,_,d,p,v,_,t,u,e⟩ := g
  have q := matchBack f.full t u e
  constructor
  · intro i l
    by_cases y : i<r-32
    · rw [(Back.prior f.1) _ y];exact same (by omega)
    let j := (i-(r-32)).toNat
    have c := q j (by unfold j;omega)
    rw [show r-32+↑j=i by unfold j;omega,pre,left (by unfold j;omega),
      read _ _ (by unfold j;omega)] at c
    exact c.trans (same (by unfold j;omega))
  intro i l
  have h := q (33-a.D+i) (by omega)
  rw [show r-32+↑(33-a.D+i:Nat)=r+1-↑a.D+↑i by omega,
    pre,right (by omega),show 33-a.D+i-(33-a.D)=i by omega,left l] at h
  exact h

theorem Fits.incompatible {s p : Int} (f : Fits x r a) (g : Valid a b) (h : Base x s p) :
    s≤r := by
  apply Int.le_of_not_gt
  intro u
  have c := Phase.agree f.1 h
  have z := f.2 0 g.1
  rw [Int.natCast_zero,Int.add_zero,h _ u] at z
  exact g.2.1 (z.symm.trans (same (by omega)))

end Rule30.QueueVeto.FuseTrack.Splice
