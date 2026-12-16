import Rule30.QueueVetoDeliveryJob

/-! A physically rejected copy. Change only its actual second
operand at the meeting, keeping every lower cell fixed. The same
gate then drives the opposite wire without disturbing any lower ray. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open CyclicScan
variable {x y : Row} {j : Int} {k : Kind} {a b : Bool}

def switch (x : Row) (j : Int) (k : Kind) := Duet.change x (j+↑(span k)) true

theorem Ready.swapped (s : Ready x j k a b) : Ready (switch x j k) j k a (!b) := by
  have h : span k<size k := by unfold size gap;omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    rw [switch,Duet.change.other _ _ _ (by omega),s.prefixBits i l]
  · rw [switch,Duet.change.bit,s.permit,Bool.xor_true]
  · rw [switch,Duet.change.other _ _ _ (by omega),s.pulse]
  intro i u v
  rw [switch,Duet.change.other _ _ _ (by omega),s.between _ u v]

theorem Ready.retained (s : Ready x j k a b) (t : Nat) (l : t≤wait k) :
    ∀i<j,frame (switch x j k) t i=frame x t i := by
  induction t with
  | zero =>
    intro i u
    rw [Ruler.origin,Ruler.origin,switch,Duet.change.other _ _ _ (by omega)]
  | succ t ih =>
    intro i u
    have q (r : Int) (e : r<j+2) : frame (switch x j k) t r=frame x t r := by
      by_cases v : r<j
      · exact ih (by omega) r v
      rw [show r=j+↑(r-j).toNat by omega,
        s.swapped.control t l _ (by omega),s.control t l _ (by omega)]
    rw [HiddenTile.advance,HiddenTile.advance x t,q _ (by omega),q _ (by omega),q _ (by omega)]

/-- The 175 western rays suffice to preserve the 72-step response
at the local station, before the later command is fitted. -/
def Stock (x : Row) (j : Int) := ∀i, j-175≤i → i<j →
    x i=Coupler.install (j-31) true i

def response (x : Row) (j : Int) (v : Bool) :=
  (v=true → ∀t≤72, ¬hit (run x t) (j-31)) ∧
  (v=false → Queue.Tower.Sentry.Canal.First x (j-31) 72 ∧
    Packet.Has (run x 72) (j-31+1) 16 0xadb)

theorem Stock.result (h : Stock x j) (v : Bool) (g : x j=v) : response x j v := by
  let y : Row := fun i => if j-175≤i then x i else Coupler.install (j-31) true i
  have s : Coupler.Panel y (j-31) := by
    apply (Coupler.panel _ true).free
    intro i e
    unfold y;split
    · exact h i (by omega) (by omega)
    rfl
  have atTop : y (j-31+31)=v := by
    rw [Int.sub_add_cancel]
    exact (if_pos (by omega : j-175≤j)).trans g
  have equal (t : Nat) (l : t≤72) (r : Int) (m : j-31≤r) :
      run x t r=run y t r := by
    apply light_cone
    intro i e _
    exact (if_pos (by omega : j-175≤i)).symm
  have same (t : Nat) (l : t≤72) : hit (run x t) (j-31) ↔ hit (run y t) (j-31) := by
    rw [hit,hit,equal t l _ (by omega),equal t l _ (by omega)]
  constructor
  · intro a t l f
    have q := (s.block (atTop.trans a)).1 0 t
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at q
    exact q ((same t l).mp f)
  intro a
  obtain ⟨z,d⟩ := s.send (atTop.trans a) 0
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at z d
  refine ⟨⟨(same 72 (by decide)).mpr z.1,fun t l f => z.2 t l ((same t (by omega)).mp f)⟩,?_⟩
  intro i l
  rw [equal 72 (by decide) _ (by omega)]
  exact d.2 i l

end Rule30.QueueVeto.Delivery
