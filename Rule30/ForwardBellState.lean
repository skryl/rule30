import Rule30.ForwardBellWrite

/-!
A command advances the real slot once. Internal contacts never
increment the real slot or emit a report. The full statement
keeps the original program, both sensor positions and the timing
walker on one unedited trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Pulse (Word)
open ForwardTandem (Film)
open ForwardLocal (Steps steps)
open Duet (slot Slot nextSlot)
open Sync (age)
open CTS (Config halted next)

def Pop (L : Film) (z : Nat) (x y : Lane) :=
  Read L x.pos y.pos ∧ Steps (rate z) x.credit (y.pos.h-x.pos.h) y.credit

def Command (L : Film) (z : Nat) (i : Slot p) (x y : Lane) :=
  ∃ b u, data L i x.pos=some b ∧ Pop L z x u ∧ Emit L z i.next (i.rule b) u y

def Active {p : Target} (O z : Nat) (i : Slot p) (x : Lane) (c : Config p.prog) :=
  Live O z x ∧ ∃ j, c.phase=phase p j ∧ i=slot p j ∧ O+x.pos.t=age p z j c.tape

variable {L : Film} {O z j : Nat} {p : Target} {x y r : Lane} {i : Slot p}
  {c : Config p.prog} {w : Word} {b : Bool}

theorem Pop.unique (f : Pop L z x y) (g : Pop L z x r) : y=r := by
  have e := f.1.unique g.1
  have m := f.2.exact
  rw [e] at m
  cases y
  cases r
  exact (Lane.mk.injEq ..).mpr ⟨e,m.trans g.2.exact.symm⟩

theorem Command.unique (f : Command L z i x y) (g : Command L z i x r) : y=r := by
  obtain ⟨_,_,u,h,k⟩ := f
  obtain ⟨_,_,v,l,m⟩ := g
  obtain rfl := Option.some.inj (u.symm.trans v)
  obtain rfl := h.unique l
  exact k.unique m

theorem realPop (f : Traces L O) (g : Live O z x)
    (e : O+x.pos.t=age p z j (b::w)) :
    ∃ y, Pop L z x y ∧ Live O z y ∧ O+y.pos.t=age p z (j+1) w := by
  obtain ⟨a,h,k,d⟩ := pop f g.1 e
  have u := h.moves.1
  refine ⟨⟨a,x.credit+↑(rate z)*↑(a.h-x.pos.h)⟩,⟨h,steps _ _ _⟩,⟨k,?_⟩,d⟩
  change x.credit+↑(rate z)*↑(a.h-x.pos.h)=↑(rate z)*(a.h:Int)
  rw [g.2,←Int.mul_add,←Int.ofNat_add,Nat.add_sub_of_le u]

theorem Active.seen (f : Traces L O) (g : Active O z i x c) :
    status L i x.pos=Trio.status (decide (c.phase=p.mark)) c.tape.head? := by
  obtain ⟨_,j,u,rfl,e⟩ := g
  rw [column f e,u,armed]

theorem Active.step (f : Traces L O) (g : Active O z i x c) (h : ¬halted c) :
    ∃ y, Command L z i x y ∧ Active O z i.next y (next c) := by
  obtain ⟨l,j,u,rfl,e⟩ := g
  cases c with
  | mk a t =>
    dsimp only at u e
    subst a
    cases t with
    | nil => exact False.elim (h rfl)
    | cons bit t =>
      obtain ⟨a,v,k,r⟩ := realPop f l e
      let w := (slot p j).rule bit
      obtain ⟨y,m,o,d⟩ := Route.emit f k r (by omega) w
      have tr : next (Config.mk (phase p j) (bit::t))=
          Config.mk (phase p (j+1)) (t++w) := by
        unfold w
        cases bit <;> simp [next,Duet.Slot.rule,slot] <;> exact Fin.ext (rotation p j)
      rw [tr,nextSlot]
      refine ⟨y,⟨bit,a,symbol f e,v,?_⟩,o,j+1,rfl,rfl,d⟩
      rw [nextSlot]
      exact m

theorem Active.advance (f : Traces L O) (g : Active O z i x c)
    (h : Command L z i x y) : Active O z i.next y (next c) := by
  have u : ¬halted c := by
    intro e
    obtain ⟨b,_,v,_⟩ := h
    rw [data,g.seen f,(Trio.decode ..).1,e] at v
    contradiction
  obtain ⟨_,m,r⟩ := g.step f u
  rw [h.unique m]
  exact r

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
