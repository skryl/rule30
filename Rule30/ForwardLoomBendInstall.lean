import Rule30.ForwardLoomBendFeed
import Rule30.ForwardLoomBendLight

/-! A single distant switch supplies the second item. The western
program, including the stored bit, is independent of the switch.
All stages occur on the same ordinary Rule 30 trajectory. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile Ruler
open HiddenTile.Fir (view)
open HiddenTile.Willow (pair encode)
open Two.Feedback.Five (Held)

def guard (t : Nat) := (ground t (-24)).toNat+2*(ground t (-23)).toNat
def setup (n : Nat) := date n + 27
def install (n : Nat) (q b : Bool) (y : Row) : Row := fun i =>
  if i<inlet n-24 then Restart.under guard (-24) (date n) (first q y) i
  else input n b i

variable (n : Nat) (q b : Bool) (y : Row)

theorem switch (j : Int) :
    install n q false y j≠install n q true y j ↔ j=sender n+11 := by
  rw [install,install]
  split
  · simp;unfold inlet Phase.lip at *;omega
  exact single n j

theorem upper (t : Nat) (i : Int) (h : inlet n-24≤i-↑t) :
    run (install n q b y) t i=run (input n b) t i := by
  apply light_cone
  intro j l _
  rw [install,if_neg (by omega)]

theorem launch : Contact (run (install n q b y) (date n)) (!b) q y := by
  have w := here n
  constructor
  · have a := arrive n b
    refine ⟨?_,fun e => ?_⟩
    · intro i l
      rw [upper _ _ _ _ _ _ (by omega)]
      exact a.1 _ l
    rw [upper _ _ _ _ _ _ (by omega)]
    exact a.2 e
  rw [← Nat.zero_add (date n)]
  apply Restart.realized (x:=install n q b y) (t:=0) (d:=date n) (c:=guard) (y:=first q y) (j:= -24)
  · intro i l
    rw [run,install,if_pos (by omega)]
  intro t l i m
  rw [Nat.zero_add,frame,upper _ _ _ _ _ _ (by omega)]
  have e : run (input n b) t (-24-↑(date n)-↑(0:Nat)+↑i+↑t)=ground t (-24+↑i) := by
    cases b
    · change run (idle n) t _=_
      rw [still,rest]
      congr 1;omega
    change run (seed n false) t _=_
    rw [lower n (by omega) _ (by omega),rest]
    congr 1;omega
  rw [e,guard]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact (show ∀ c e : Bool,c=(c.toNat+2*e.toNat).testBit 0 by decide) _ _
  exact (show ∀ c e : Bool,e=(c.toNat+2*e.toNat).testBit 1 by decide) _ _

theorem writing :
    let x := install n q b y
    Armed (run x (date n+16)) q y ∧ run x (date n+16) (-8)=b ∧ run x (date n+20) (-4)=b := by
  have h := (launch n q b y).writer
  dsimp only
  rwa [←run_add,←run_add,Bool.not_not] at h

theorem onboard :
    Held (view (run (install n q b y) (setup n)) (-20)) y (encode (pair q b)) := by
  obtain ⟨h,v,_⟩ := writing n q b y
  have a := h.receive
  rwa [catchAt,v,←run_add,show date n+16+11=setup n by unfold setup;omega] at a

end Rule30.ForwardLoom.Bend.Intake
