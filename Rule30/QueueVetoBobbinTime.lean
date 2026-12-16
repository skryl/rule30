import Rule30.QueueVetoBobbinHead

/-! The scan and sender both operate after a genuine Bobbin
command has launched. On a high logical head the response fits
inside that same command, whose enabled appendant is X. -/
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
open Queue.Binary (State)
open Queue.Fast (shape)

def stamp (w : Word) := elapsed program (input w)
def commandAt (w : Word) (i : Nat) := rate*(epoch w+stamp w i)

variable (w : Word) (k : Nat)

theorem initialAge : (clock w k).E=age 0 (input w) := rfl

theorem active (i : Nat) (h : i≤index w.length+1) : live program (input w) i :=
  fun j r => working w j (Nat.lt_of_lt_of_le r h)

theorem command (i : Nat) (h : i≤index w.length) :
    let c := clock w k
    let t := stamp w i
    let s := current w i
    State c s t ∧ parse c (Queue.Fast.raw program).length (c.row t) i s.tape=true ∧
    ∃ d, 0<d ∧ (∀r, Move c (shape program) (c.row t) r ↔ r=d) ∧
      t+d=stamp w (i+1) ∧ State c (CTS.next s) (t+d) :=
  Queue.Binary.move (table w k) (initialAge w k) (active w (i+1) (by omega))

theorem projection (i : Nat) : frame (line w k) (commandAt w i)=(clock w k).row (stamp w i) :=
  (row_eq w k _).symm

theorem unique (i j : Nat) (v : Word) (h : i≤index w.length+1) :
    parse (clock w k) (Queue.Fast.raw program).length (frame (line w k) (commandAt w i)) j v=
      true ↔ i=j ∧ v=(current w i).tape := by
  obtain ⟨_,u,z⟩ := Queue.Binary.reaches (initialAge w k) (active w i h)
  rw [projection]
  exact Queue.Binary.parsed _ u z j v

theorem ordered (i j : Nat) (l : i<j) (h : j≤index w.length+1) : commandAt w i<commandAt w j :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Queue.Binary.earlier (table w 0) (initialAge w 0) (active w j h) l) _) speed

theorem launch : commandAt w (index w.length)=tick w := by
  have e := (Queue.Binary.reaches (initialAge w 0) (active w (index w.length) (by omega))).2.1
  change epoch w+stamp w _=age _ (current w _).tape at e
  rw [commandAt,e,(front w).1];rfl

theorem earlier (j : Nat) (h : j<writes w.length) :
    let i := writeAt w.length j
    commandAt w i<commandAt w (i+1) ∧ commandAt w (i+1)<opening w.length k ∧
    ∃u, (current w i).tape=true::u ∧ (current w (i+1)).tape=u++Y := by
  obtain ⟨l,r⟩ := productive w j h
  refine ⟨ordered w _ _ (by omega) (by unfold index;omega),?_,r⟩
  have a := follow w k
  rw [←launch] at a
  exact Nat.lt_trans (ordered w _ _ (by unfold index;omega) (by omega)) a

theorem reserve (q : parity w=false) :
    unit w.length*size w.length*42≤commandAt w (index w.length+1) := by
  let n := w.length
  let i := index n
  obtain ⟨e,l,u,v⟩ := front w
  rw [q,Bool.not_false] at v
  obtain ⟨_,d,r⟩ := Queue.Binary.reaches (initialAge w 0) (active w i (by unfold i n;omega))
  change (clock w 0).E+stamp w i=age i (current w (index w.length)).tape at d
  change (current w (index w.length)).tape.length≤_ at r
  rw [e,v] at d r
  have m := Queue.Binary.rawMove _ (table w 0) d r
  obtain ⟨_,_,t,_,p,g,_⟩ := command w 0 i (Nat.le_refl _)
  have z : t=Queue.Binary.cost program i true u := (m t).mp ((p t).mpr rfl)
  have h : i+1+u.length=i+extent n := by rw [v,List.length_cons] at l;unfold n;omega
  change unit n*size n*42≤rate*(epoch w+stamp w (i+1))
  rw [←g,z,Queue.Binary.cost,h,Nat.pow_add,show i=index n from rfl,emitted,
    show body X=33 from rfl,unit,scale,size,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [←Nat.mul_assoc (2^index n) (2^extent n)]
  omega

theorem inTime (q : parity w=false) (l : k≤size w.length) :
    trigger w.length k+72<commandAt w (index w.length+1) :=
  Nat.lt_of_lt_of_le (latest _ _ l) (reserve w q)

end Rule30.QueueVeto.Bobbin
