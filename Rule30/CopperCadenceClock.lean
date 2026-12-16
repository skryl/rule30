import Rule30.CopperCadenceProgram

/-! The ordinary eight-appendant motion, including every resumed command, uses the marker-free header. Moving reads through the nominated high are single raw cells. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word) (b : Bool)

def visit (j : Nat) := (rig P n z).period*Queue.Binary.elapsed (Chant.program P) (input n z b) j
def moving (j : Nat) : Row := fun i => frame (row P n z b) (visit P n z b j) (i-Chant.base (rig P n z))
def spot (j : Nat) := (clock P n z b).tap (j+1)-Chant.base (rig P n z)+↑(visit P n z b j)
def raw (j : Nat) := run (row P n z b) (visit P n z b j) (spot P n z b j)

theorem exactAt (q : Socket) (u : Word) (t : Nat) :
    (fun i => frame (Chant.board q u) (q.period*t) (i-Chant.base q))=(Chant.reader q u).row t :=
  funext (Chant.physical q u _)

theorem actualRow (j : Nat) :
    moving P n z b j=(clock P n z b).row (Queue.Binary.elapsed (Chant.program P) (input n z b) j) :=
  exactAt (rig P n z) (input n z b) (Queue.Binary.elapsed (Chant.program P) (input n z b) j)

def Normal (j : Nat) (s : CTS.Config (Chant.program P)) :=
    let c := clock P n z b
    let x := moving P n z b j
    (∀i w,parse c (header P) x i w=true ↔ j=i ∧ w=s.tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape (Chant.program P)) x v ↔ v=t) ∧
        visit P n z b j+(rig P n z).period*t=visit P n z b (j+1)

theorem normal (j : Nat) (a : live (Chant.program P) (input n z b) (j+1)) :
    Normal P n z b j (stateAt P n z b j) := by
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (c:=clock P n z b) rfl
    (p:=Chant.program P) (w:=input n z b) (k:=j) (fun i h => a i (by omega))
  obtain ⟨_,_,t,d,g,h,_⟩ := Queue.Binary.move (loaded P n z b) rfl a
  rw [Normal,actualRow]
  refine ⟨Queue.Binary.parsed _ e l,t,d,g,?_⟩
  rw [visit,visit,←Nat.mul_add,h]

theorem resumedClock {H : Prop} (h : Emitter P (word z) H) (j : Nat) :
    Normal P n z false (startAt n z+j)
      (iterateSource CTS.next (Track.Latch.initial P (word z)) j) := by
  rw [←later]
  exact normal _ _ _ _ _ (ready n h false _)

theorem alignedHead (q : Socket) (u : Word) (t : Nat) {a : Bool} {w : Word} {j : Nat}
    (h : j≤q.command) (d : age 0 u+t=age j (a::w)) :
    a=(Chant.reader q u).row t (q.clock.tap (j+1)) := by
  change a=frame (Chant.seed q u) (q.clock.P*t) (q.clock.tap (j+1))
  have v : ∀i≥q.ray,Chant.seed q u i=q.clock.row (q.entry u) i := Chant.rail q u
  rw [Ruler.same v _ _ (Coupler.Copy.ordered q h),←q.clock.add,Socket.entry,Nat.add_assoc,d,
    GuardMarch.phase,←Nat.add_assoc,q.clock.stride,Socket.bias,
    GuardBank.adjusted _ _ _ (show j<q.command+1 by omega)]
  cases a <;> simp [Bool.toNat] <;> omega

theorem head {j : Nat} (h : j≤K n) (g : live (Chant.program P) (input n z b) (j+1)) :
    (stateAt P n z b j).tape.head?=some (raw P n z b j) := by
  obtain ⟨a,w,r⟩ : ∃a w,(stateAt P n z b j).tape=a::w := by
    cases e : (stateAt P n z b j).tape with
    | nil => exact False.elim (g j (by omega) e)
    | cons a w => exact ⟨a,w,rfl⟩
  let q := rig P n z
  let u := input n z b
  let t := Queue.Binary.elapsed (Chant.program P) u j
  have d : age 0 u+t=age j (a::w) := by
    have f := (Queue.Binary.reaches (p:=Chant.program P) (c:=clock P n z b) (k:=j) (w:=u)
      rfl (fun i l => g i (by omega))).2.1
    change _=age j (stateAt P n z b j).tape at f
    rw [r] at f
    exact f
  rw [r,List.head?_cons]
  apply congrArg some
  change a=moving P n z b j ((clock P n z b).tap (j+1))
  rw [actualRow,clock,Chant.tap _ _ (show j≤q.command from h)]
  exact alignedHead q u t (a:=a) (w:=w) h d

end Rule30.Copper.Cadence
