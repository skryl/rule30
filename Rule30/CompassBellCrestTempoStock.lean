import Rule30.CompassBellCrestFiveSwitch

/-! A recurrent 13-step NOR gate. All cells above the
two input sites may have arbitrary values. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo
open Turn (Present path pathStep)

set_option exponentiation.threshold 25000

def packet : Nat := 0x603ff
def hem : Nat :=
  0x301fffb8d33e6408f8cd9fbf1f5528ec476ca4b1989b94b0ddd208a42afc90f7e2119d5d37415e35fae1e72527acb5eeeb49386ec5828dc284578c09a9ab2d742f3a88bf449f1790e1d4e54e42d9263c1e763e06931dd3941db0e51d77de4f9e518b19c09cbadecdf973732b3bcc95826007e9aa9b37dbc3bc858ccbb56fdb41c06ec05
def stamp := 2^12238*hem+(Five.Tail.twice >>> 8238)%2^12238
def bank (v : Nat) := (13290,2^13288*v+stamp)

theorem shape : stamp<2^13288 ∧
    stamp%2^26=(stamp >>> 12238)%2^26 ∧ stamp >>> 13269=packet ∧
    stamp >>> 13264=0xc07ffe := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem checked : ∀v : Fin 4,
    13269≤(path (bank v.val) 13).1 ∧
    (path (bank v.val) 13).2%2^13269=stamp >>> 19 := by decide +kernel

def West (x : Row) (j : Int) :=
  Strip x (j-13288) 13288 stamp ∧ ∀i<j-1024,x (i-12238)=x i

variable {x : Row} {j : Int}

theorem overlap (i : Nat) (hi : i<26) :
    stamp.testBit i=stamp.testBit (12238+i) := by
  have g := congrArg (fun v : Nat => v.testBit i) shape.2.1
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,
    Bool.true_and] using g

theorem West.back (p : West x j) (t : Nat) (i : Int) (hi : i+↑t<j-1024) :
    run x t (i-12238)=run x t i := by
  induction t generalizing i with
  | zero => exact p.2 _ (by omega)
  | succ t ih =>
    rw [run,step,step,show i-12238-1=i-1-12238 by omega,show i-12238+1=i+1-12238 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem West.last (p : West x j) : Strip x (j-19) 19 packet := by
  intro i hi
  rw [←shape.2.2.1,Nat.testBit_shiftRight,show j-19+↑i=j-13288+↑(13269+i) by omega]
  exact p.1 _ (by omega)

theorem West.last24 (p : West x j) : Strip x (j-24) 24 0xc07ffe := by
  intro i hi
  rw [←shape.2.2.2,Nat.testBit_shiftRight,show j-24+↑i=j-13288+↑(13264+i) by omega]
  exact p.1 _ (by omega)

theorem West.nor (p : West x j) : run x 13 (j-6)=(!(x j || x (j+1))) := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 2
  have z : Present x (j-19) 0 (21,2^19*v+packet) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=19) p.last w (by decide)
  have h := pathStep z 13
  rw [Present] at h
  have k : ∀v : Fin 4, let f := path (21,2^19*v.val+packet) 13
             1≤f.1 ∧ f.2.testBit 0=(!(v.val.testBit 0 || v.val.testBit 1)) := by decide +kernel
  obtain ⟨a,b⟩ := k ⟨v,l⟩
  have g := (h 0 a).trans b
  have r := w 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  have z1 := w 1 (by decide)
  rw [Int.natCast_one] at z1
  rw [r,z1]
  rwa [Ruler.frame,show j-19+↑(0:Nat)+↑(13:Nat)=j-6 by omega] at g

theorem West.core (p : West x j) :
    Strip (run x 13) (j-13275) 13269 (stamp >>> 19) := by
  obtain ⟨v,l,w⟩ := Restart.packed x j 2
  have z : Present x (j-13288) 0 (bank v) := by
    rw [Present,Ruler.origin]
    exact Pace.join (l:=13288) p.1 w shape.1
  have g := pathStep z 13
  rw [Present] at g
  have h := g.trim (checked ⟨v,l⟩).1 (checked ⟨v,l⟩).2
  intro i hi
  have r := h i hi
  rwa [Ruler.frame,show j-13288+↑i+↑(13:Nat)=j-13275+↑i by omega] at r

theorem West.window (p : West x j) :
    Strip (run x 13) (j-6-13288) 13288 stamp := by
  intro i hi
  by_cases e : i<19
  · have f := p.back 13 (j-6-13288+↑i+12238) (by omega)
    rw [Int.add_sub_cancel] at f
    have h := p.core (12219+i) (by omega)
    rw [Nat.testBit_shiftRight,show 19+(12219+i)=12238+i by omega] at h
    rw [f,overlap _ (by omega),show j-6-13288+↑i+12238=j-13275+↑(12219+i) by omega,h]
  have h := p.core (i-19) (by omega)
  rw [Nat.testBit_shiftRight,show 19+(i-19)=i by omega,
    show j-13275+↑(i-19)=j-6-13288+↑i by omega] at h
  exact h

theorem West.next (p : West x j) :
    West (run x 13) (j-6) := by
  refine ⟨p.window,?_⟩
  intro i hi
  by_cases e : i+13<j-1024
  · exact p.back _ _ e
  let k := (i-j+1056).toNat
  have h := (p.window k (by unfold k;omega)).trans (overlap k (by unfold k;omega))
  have f := p.window (12238+k) (by unfold k;omega)
  rw [show j-6-13288+↑k=i-12238 by unfold k;omega] at h
  rw [show j-6-13288+↑(12238+k)=i by unfold k;omega] at f
  exact h.trans f.symm

end Rule30.HiddenTile.Difference.Pivot.Tempo
