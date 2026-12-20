import Rule30.GridRevisitPhaseWheelAlarm

/-!
A 122-cell launch for each of the four incoming states. The western
program is shared between all launches, including its terminal detector.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenFollow.Loop.Refire (East)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past base)

def cap : Fin 4 → Nat
  | 0 => 0xdc8ccb5f3ba57ef24d673a767abd58
  | 1 => 0x257376e06baf6ac332f93b51dc1fbdf
  | 2 => 0x17d975dc89cb723eb3f9b4c21ac095f
  | 3 => 0x2fa8efc99898810e248cbcc21ac095f

def launch (w : Row) (j : Int) (i : Fin 4) : Row :=
  fun r => if r<j then w r else (cap i).testBit (r-j).toNat

theorem starts (w : Row) (j : Int) (i : Fin 4) :
    Edge (launch w j i) j .a i ∧ ∀r,r<j → launch w j i r=w r := by
  have h : East (launch w j i) j (cap i) := by
    intro r
    rw [launch,if_neg (by omega),show (j+↑r-j).toNat=r by omega]
  have e := (by decide +kernel : ∀i,HiddenFollow.Phase.Bridge.check
    (Lane.a.state i) (Lane.a.offset i) 30 (cap i)=true) i
  exact ⟨HiddenFollow.Phase.Bridge.verified h e,fun r l => if_pos l⟩

theorem silent (w : Row) (j : Int) (i : Fin 4) (r : Int) (u : j+122≤r) :
    launch w j i r=false := by
  have h : cap i%2^122=cap i := Nat.mod_eq_of_lt ((by decide : ∀i,cap i<2^122) i)
  rw [launch,if_neg (by omega),←h,Nat.testBit_mod_two_pow,decide_eq_false (by omega),
    Bool.false_and]

def initial (i : Fin 4) (n : Nat) : Row :=
  let D := 2647*n+6106
  launch (receiver D n) (origin D n) i

theorem outside (i : Fin 4) (n : Nat) :
    let D := 2647*n+6106
    Past (initial i n) (limit D n) ∧ ∀r,origin D n+122≤r → initial i n r=false := by
  let D := 2647*n+6106
  refine ⟨?_,silent _ _ _⟩
  intro r h
  have l : limit D n≤origin D n := by
    unfold limit origin base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
      HiddenTile.Buffer.center
    omega
  change r<limit D n at h
  rw [initial,(starts _ _ _).2 r (show r<origin D n by omega)]
  exact exterior D n _ h

theorem alarm (i : Fin 4) (n s : Nat) :
    detector.fires (run (initial i n) s) ↔
    s=Dock.date (2647*n+6106) ∧ advance i n=1 := by
  let D := 2647*n+6106
  obtain ⟨a,b⟩ := starts (receiver D n) (origin D n) i
  exact detect (n:=n) (t:=0) rfl a b s

end Rule30.Grid.Revisit.PhaseCounter.Wheel
