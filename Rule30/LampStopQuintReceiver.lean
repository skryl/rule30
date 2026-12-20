import Rule30.LampStopQuintPin
import Rule30.GridRevisitPhaseInfluence

/-!
Convert the earliest distinguishing edge of a Quint state into the
input of the fixed all-time alarm. The west depends on the nominal
delivery time and polarity. It never depends on the register value.
-/
namespace Rule30.LampStop.Quint.Receiver
open HiddenTile
open Ruler (frame)
open Restart (under ladder rewind Past base)
open Borrow.Toggle (Word canonical)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {x y : Row} {j : Int} {d : Nat} {w : Word} {c : Bool} {s : State}

private theorem effective (q : Fin 4) (z : Nat → Bool) (i : Nat) :
    ladder q.val z (i+1)=ladder (canonical q.val) z (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4, ∀b : Bool,
      Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      Station.prepend ((canonical q.val).testBit 0,(canonical q.val).testBit 1) b) q (z 0)
  | succ i ih => rw [ladder,ih];rfl

theorem restore {a : Nat → Nat}
    (h : ∀i,i<j-↑d → x i=under a j d y i)
    (g : ∀r,r<d → ∃q : Fin 4,Strip (frame x r) (j-↑d) 2 q.val ∧ canonical q.val=a r) :
    ∀i,i<j → run x d i=y i := by
  let z := fun r : Nat => y (j-↑r-1)
  have trace (r u : Nat) (e : r+u=d) :
      ∀i : Nat, frame x r (j-↑d-↑i-1)=rewind a r u z i := by
    induction r generalizing u with
    | zero =>
      intro i
      rw [Ruler.origin,h _ (by omega),under,
        show (j-↑d-(j-↑d-↑i-1)-1).toNat=i by omega,show u=d by omega]
    | succ r ih =>
      obtain ⟨q,b,v⟩ := g r (by omega)
      apply Restart.recover b (y:=rewind a (r+1) u z)
      intro i
      rw [effective,v,ih (u+1) (by omega)]
      rfl
  intro i hi
  have a := trace d 0 rfl (j-i-1).toNat
  rw [frame,show (j-↑d)-↑(j-i-1).toNat-1+↑d=i by omega,rewind] at a
  dsimp only [z] at a
  rwa [show j-↑(j-i-1).toNat-1=i by omega] at a

def inlet (j : Int) (c : Bool) (y : Row) : Row := fun i =>
  if i=j then false else if i=j-1 then c
  else under (fun _ => canonical c.toNat) j 1 y i

theorem beacon (h : Fits x j (inlet j c y)) :
    (∀i,i<j → run x 1 i=y i) ∧ run x 1 j=(c ^^ x (j+1)) := by
  have r : x j=false := by rw [h _ (by omega),inlet,if_pos rfl]
  have e : x (j-1)=c := by rw [h _ (by omega),inlet,if_neg (by omega),if_pos rfl]
  refine ⟨?_,?_⟩
  · apply restore (a:=fun _ => canonical c.toNat)
    · intro i l
      rw [h _ (by omega),inlet,if_neg (by omega),if_neg (by omega)]
    intro t l
    rw [show t=0 by omega,Ruler.origin,Int.natCast_one]
    refine ⟨⟨c.toNat,by cases c <;> decide⟩,?_,rfl⟩
    intro i l
    change x (j-1+↑i)=c.toNat.testBit i
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero,e]
      cases c <;> decide
    rw [Int.natCast_one,Int.sub_add_cancel,r]
    cases c <;> decide
  change localRule (x (j-1)) (x j) (x (j+1))=_
  rw [localRule,e,r,Bool.false_or]

def cap (d : Nat) := base (Turn.extent (Dock.size d) 78)

theorem bounded (d : Nat) : cap d ≤ Dock.port d := by
  unfold cap Restart.base Dock.port Turn.origin Turn.port Buffer.center
  omega

theorem past (d : Nat) (c : Bool) :
    Past (inlet (Dock.port d) c (Dock.terminal d)) (cap d-4) := by
  have q : Past (Dock.terminal d) (cap d) := Turn.west (Dock.size d) [Dock.invert]
  have b := bounded d
  intro i l
  rw [inlet,if_neg (by omega),if_neg (by omega)]
  exact q.underneath b _ _ _ l

def endcap (d : Nat) (c : Bool) :=
  under (initial 0).clock (Dock.port d+1) 6 (inlet (Dock.port d) c (Dock.terminal d))

theorem finite (d : Nat) (c : Bool) : Past (endcap d c) (cap d-28) := by
  have b := bounded d
  rw [show cap d-28=cap d-4-4*↑(6:Nat) by omega]
  exact (past d c).underneath (j:=Dock.port d+1) (by omega) _ _

theorem release (h : Fits x (Dock.port d+8) (face (Dock.port d+8) s (endcap d c))) :
    (∀i,i<Dock.port d → run x 7 i=Dock.terminal d i) ∧
      run x 7 (Dock.port d)=(c ^^ decide (s=3)) := by
  let p := Dock.port d
  have g : Strip x (p+8-13) 14 (initial s).bits := by
    intro i l
    rw [h _ (by dsimp only [p] at *;omega)]
    exact face_sites _ _ _ i l
  have v := valid s x (p+8) g
  have a : Fits (run x 6) p (inlet p c (Dock.terminal d)) := by
    have b : ∀i,i<p+1-↑(6:Nat) → x i=endcap d c i := by
      intro i l
      change i<Dock.port d+1-↑(6:Nat) at l
      rw [h _ (by omega),face,if_pos (by omega)]
    intro i l
    refine restore b ?_ i (by omega)
    intro r l
    obtain ⟨q,z,e⟩ := v r (by omega)
    have k : ∀i : State, ∀t : Fin 6,(initial i).clock t.val=(initial 0).clock t.val := by
      decide +kernel
    rw [show p+8-13=Dock.port d+1-↑(6:Nat) by dsimp only [p];omega] at z
    exact ⟨q,z,e.trans (k s ⟨r,l⟩)⟩
  obtain ⟨q,z,e⟩ := v 6 (by decide)
  have i := z 0 (by decide)
  rw [frame,show p+8-13+↑(0:Nat)+↑(6:Nat)=p+1 by omega] at i
  have l : ∀r : State, ∀q : Fin 4, canonical q.val=(initial r).clock 6 →
      q.val.testBit 0=decide (r=3) := by decide +kernel
  have f := beacon a
  rw [i,l s q e] at f
  rw [show 7=6+1 by decide,run_add]
  exact f

end Rule30.LampStop.Quint.Receiver
