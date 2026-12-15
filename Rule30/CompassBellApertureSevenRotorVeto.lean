import Rule30.CompassBellApertureSevenRotorLoad

/-!
Every command generates a request after 55 ticks at the moving
front. Its adjacent veto is the complement of the command. On a
changed copy the request therefore passes at the very next tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor
open FeedRail

def piece (b : Bool) (x : Nat) := if b then quick x else train 2 x

theorem pieceClip (b : Bool) (x : Nat) : piece b x%2^68=piece b (x%2^38) := by
  cases b
  · exact Motion.combine (Motion.combine (show x%2^38=x%2^38 by rfl) 15 brick) 15 brick
  exact quickClip x

theorem rearrange (r : Nat) (b : Bool) (x : Nat) :
    act r b (row (train (r+2) x))=shift (15*r) (row (piece b x)) := by
  cases b
  · rw [←trainPair,shiftTrain r];rfl
  rw [shifted,shiftTrain];rfl

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem signalCheck (b : Bool) :
    Motion.check 1 2 (· == 2*(!b).toNat) (portion 0 55) ⟨68,fleet.map (piece b)⟩=true := by
  cases b <;> decide +kernel

theorem signal {x : Nat} (h : Onward x) (b : Bool) :
    Prefix (run (row (piece b x)) 55) 2 (2*(!b).toNat) := by
  have e : piece b x%2^68∈fleet.map (piece b) := by
    rw [pieceClip]
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  obtain ⟨_,f⟩ := Motion.sound (x:=piece b x)
    (p:=⟨68,fleet.map (piece b)⟩) e (signalCheck b)
  obtain ⟨_,_,g⟩ := both h 0 b
  rw [rearrange,Nat.mul_zero,shift_zero] at g
  have p : Prefix (row (piece b x)) (2+55) (piece b x) := fun i _ => right _ _ i
  have u := p.part (d:=0) (k:=55) (fun _ l => Seven.left _ _ l)
    (fun j l => g.silent j (by cases b <;> simp [length] <;> omega))
  intro j w
  exact (u j w).trans (Match.same (beq_iff_eq.mp f) j w)

def contact (r : Nat) : Int := 15*r+1
def Veto (r : Nat) (b : Bool) (s : Row) :=
  let z := run s 55
  z (contact r)=false ∧ z (contact r+1)=(!b)

theorem Loaded.veto {s : Row} {r : Nat} (h : Loaded s (r+2)) (b : Bool) :
    Veto r b (act r b s) := by
  obtain ⟨x,u,h⟩ := h
  have m : ∀ i : Int,i≤↑(15*r+68:Nat) →
      act r b s i=shift (15*r) (row (piece b x)) i := by
    intro i l
    rw [←rearrange]
    cases b <;> simp [act,flip,h i (by omega)]
  have a := signal u b 0 (by decide)
  have w := signal u b 1 (by decide)
  unfold Veto
  dsimp only
  rw [cone m _ _ (by unfold contact;omega),cone m _ (contact r+1) (by unfold contact;omega),
    moved,shift,shift,show contact r-↑(15*r:Nat)=1+↑(0:Nat) by unfold contact;omega,
    show contact r+1-↑(15*r:Nat)=1+↑(1:Nat) by unfold contact;omega,a,w]
  cases b <;> decide

end Rule30.Watched.Control.Seven.Edge.Rotor
