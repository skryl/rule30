import Rule30.PentaTollSwiftRepeatTrailBack

/-! The observation point tracks one of three nearby rails during
the flight. Six candidate sites always include a known high, and
the choice depends only on time modulo 101 and the rail number. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (rail date Corridor)
open Rule30.Rotor.Front.Pair.Compass (stock bit)
set_option Elab.async false
set_option maxHeartbeats 4000000

def select (i : Int) : Int :=
  if bit (i-2) then -2 else if bit (i-1) then -1 else if bit (i+7) then 7
  else if bit (i+8) then 8 else if bit (i+16) then 16 else 17

theorem choices (i : Int) :
    (select i= -2 ∨ select i= -1 ∨ select i=7 ∨ select i=8 ∨ select i=16 ∨ select i=17) ∧
    bit (i+select i)=true := by
  constructor
  · unfold select
    repeat' first | split | omega
  have h : ∀j : Fin 101,bit (j.val+select j.val)=true := by decide +kernel
  let j : Fin 101 := ⟨(i%101).toNat,by omega⟩
  have u : (j.val:Int)=i%101 := by dsimp [j];omega
  have a : select i=select j.val := by
    rw [select,select,bit.same (j:=j.val-2) (by omega),
      bit.same (i:=i-1) (j:=j.val-1) (by omega),bit.same (i:=i+7) (j:=j.val+7) (by omega),
      bit.same (i:=i+8) (j:=j.val+8) (by omega),bit.same (i:=i+16) (j:=j.val+16) (by omega)]
  rw [a,bit.same (j:=j.val+select j.val) (by omega)]
  exact h j

def lane (u : Nat) := min 5752 (u/9+64)
def chosen (u : Nat) := select (95+rail (lane u)+11*↑(99+u:Nat))
def cruising (u : Nat) : Int := -5530+(rail (lane u)+chosen u+↑u)

theorem lanes (u : Nat) (l : u≤57678) :
    -7000≤cruising u ∧ cruising u<0 ∧
    ∃m,40≤m ∧ m≤5752 ∧ u≤date m ∧
      rail m-2≤rail (lane u)+chosen u ∧ rail (lane u)+chosen u<rail m := by
  let n := lane u
  have a : n=min 5752 (u/9+64) := rfl
  have b : chosen u= -2 ∨ chosen u= -1 ∨ chosen u=7 ∨ chosen u=8 ∨
      chosen u=16 ∨ chosen u=17 := (choices _).1
  have g : -2≤chosen u ∧ chosen u≤17 := by omega
  unfold cruising
  change -7000≤ -5530+(rail n+chosen u+↑u) ∧ -5530+(rail n+chosen u+↑u)<0 ∧ _
  refine ⟨by unfold rail;omega,by unfold rail;omega,?_⟩
  let m := if chosen u<0 then n else if chosen u<9 then n-1 else n-2
  refine ⟨m,?_⟩
  change 40≤m ∧ m≤5752 ∧ u≤date m ∧
      rail m-2≤rail n+chosen u ∧ rail n+chosen u<rail m
  unfold rail date m
  split <;> first | omega | split <;> omega

variable {x : Row} {v : Nat → Rule30.Two.Feedback.Five.State}

theorem cruisingHigh (h : Eye.Watch x v) (k u : Nat) (l : u≤57678) :
    -7000≤cruising u ∧ cruising u<0 ∧ run x (anchor k+u) (cruising u)=true := by
  obtain ⟨a,b,m,g,t,p,r,w⟩ := lanes u l
  obtain ⟨y,e⟩ := h.starts k
  have z := e.free
  have c : Corridor (Holly.Home.start (fixed (run x (depart k)))) m
      (Holly.Home.label (seat (v k))) := by
    obtain ⟨_,q,s,d⟩ := z
    exact ⟨g,q,s,fun i j => d i (by unfold rail at *;omega)⟩
  have eq := c.fence p r w
  rw [Ruler.frame,Holly.Home.start,Fir.view_run,Fir.view,←run_add,fixed,Fir.view_run,
      Fir.view,←run_add,show depart k+(965+u)=anchor k+u by unfold depart anchor;omega] at eq
  refine ⟨a,b,?_⟩
  rw [cruising,show (-5530:Int)= -4740+ -790 by omega,Int.add_assoc,eq,stock,
      show 95+(rail (lane u)+chosen u)+11*↑(99+u:Nat)=
        95+rail (lane u)+11*↑(99+u:Nat)+chosen u by omega]
  exact (choices _).2

end Rule30.Penta.Toll.Swift.Trail
