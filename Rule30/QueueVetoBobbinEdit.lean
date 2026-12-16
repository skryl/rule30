import Rule30.QueueVetoBobbinStation

/-! At its actual launch, changing just the physical tap excludes
every parse with the old head. The change propagates to the
corresponding later crossing cell. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192
open CyclicScan
open Frontier.Trace (edit)

variable (w : Word) (k : Nat)

def view (z : Nat → Row) (t : Nat) : Row := fun i => z t (point w k t i)
def changeAt (t : Nat) := edit (row w k) t (point w k t (pin w k))
def before := changeAt w k (tick w)
def veto := changeAt w k (visit w k)

theorem follows (t u : Nat) : changeAt w k t (t+u)=run (changeAt w k t t) u := by
  simp only [changeAt,edit,if_neg (show ¬t+u<t by omega),
    Nat.lt_irrefl,if_false,Nat.add_sub_cancel_left,Nat.sub_self,run]

private theorem lifted (a : Int) {z : Nat → Row} {t : Nat}
    (h : ∀ u, z (t+u)=run (z t) u) (u : Nat) :
    (fun i => z (t+u) (i+↑(t+u)-a))=
      frame (fun i => z t (i+↑t-a)) u := by
  funext i
  have q : (fun j => z t (j+↑t-a))=Copper.place (z t) (↑t-a) := by
    funext j;dsimp only [Copper.place]
    congr 1;omega
  rw [q,frame,Copper.translate,h]
  congr 1;omega

theorem flow {z : Nat → Row} {t : Nat}
    (h : ∀ u, z (t+u)=run (z t) u) (u : Nat) :
    view w k z (t+u)=frame (view w k z t) u := lifted _ h u

theorem changed (t : Nat) (j : Int) :
    view w k (changeAt w k t) t j=
    if j=pin w k then !(frame (line w k) t j) else frame (line w k) t j := by
  rw [view,changeAt,edit,if_neg (by omega),Nat.sub_self,run]
  by_cases e : j=pin w k
  · rw [e,if_pos rfl,Duet.change.bit,Bool.xor_true,physical]
  rw [if_neg e,Duet.change.other _ _ _ (by unfold point;omega),physical]

theorem displaced (t u : Nat) (l : t≤u) :
    Rightmost (view w k (changeAt w k t) u) (frame (line w k) u) (pin w k) := by
  rw [show u=t+(u-t) by omega,flow _ _ (follows w k t),Ruler.add]
  apply Ruler.front
  constructor
  · rw [changed,if_pos rfl];simp
  intro i g
  rw [changed,if_neg (by omega)]

theorem chain :
    run (row w k) (tick w) (point w k (tick w) (pin w k))=parity w ∧
    run (row w k) (visit w k) (point w k (visit w k) (pin w k))=parity w ∧
    before w k (visit w k) (point w k (visit w k) (pin w k))=(!parity w) := by
  have l := follow w k
  unfold opening at l
  have d := Bool.eq_not_of_ne (displaced w k (tick w) (visit w k) (by unfold visit;omega)).1
  rw [crossing] at d
  rw [physical,physical,head,crossing]
  exact ⟨rfl,rfl,d⟩

theorem erased (m j : Nat) (v : Word) :
    ¬parse (clock w k) m (view w k (before w k) (tick w)) j ((!parity w)::v)=true := by
  obtain ⟨e,_,u,f⟩ := front w
  have d := (Queue.Binary.reaches (initialAge w k) (active w (index w.length) (by omega))).2.1
  change (clock w k).E+stamp w _=age _ (current w (index w.length)).tape at d
  rw [e,f] at d
  apply Queue.Binary.noHead d
  rw [tap_eq,←projection,launch]
  exact displaced w k _ _ (Nat.le_refl _)

end Rule30.QueueVeto.Bobbin
