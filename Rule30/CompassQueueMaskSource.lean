import Rule30.CompassQueueMaskSearch

/-!
For the single appendant 011, every one produces two more.
The source halts exactly on words containing no one. On that
branch the preserved Queue tests include an actual end event.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)
open CTS (Config next halted initial)
open Degree (grow)

theorem persists {w : Word} (a : true∈w) : ¬Halts next halted (initial grow w) := by
  have remains (c : Config grow) (e : true∈c.tape) : true∈(next c).tape := by
    rw [next]
    split
    · exact e
    · rename_i b rest d
      rw [d] at e
      cases b
      · simpa using e
      · simp [grow,Degree.output]
  have keeps (c : Config grow) (e : true∈c.tape) (t : Nat) :
      true∈(iterateSource next c t).tape := by
    induction t generalizing c with
    | zero => exact e
    | succ t ih => exact ih _ (remains c e)
  rintro ⟨t,h⟩
  have u := keeps (initial grow w) a t
  rw [halted] at h
  simp [h] at u

theorem drains {w : Word} (a : true∉w) :
    halted (iterateSource next (initial grow w) w.length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp at a
    | false =>
      have e : next (initial grow (false::w))=initial grow w := by simp [grow,initial,next]
      rw [List.length_cons,iterateSource,e]
      exact ih (by simpa using a)

theorem source (w : Word) : Halts next halted (initial grow w) ↔ true∉w :=
  ⟨fun h a => persists a h,fun a => ⟨_,drains a⟩⟩

theorem consumes {x : Row} {i j : Nat} {w : Word} (a : true∉w)
    (l : limit i w+2≤j) (h : Station.Same Degree.q j x (Degree.q.deck i w)) :
    ∃ t, Station.Travel grow x w.length t ∧
      Station.Same Degree.q j (Degree.q.after x t) (Degree.q.deck (limit i w) []) ∧
      launch i w+t=2^(limit i w) := by
  induction w generalizing x i with
  | nil =>
    exact ⟨0,.start,by simpa [limit,Panel.origin] using h,by simp [vacant,limit]⟩
  | cons b w ih =>
    cases b with
    | true => simp at a
    | false =>
      rw [consLimit] at l ⊢
      obtain ⟨f,g⟩ := Station.Same.command (p:=grow) (j:=i) (b:=false) (w:=w) h l
      rw [show production grow i false=[] from rfl,List.append_nil] at g
      obtain ⟨t,m,b,d⟩ := ih (by simpa using a) l g
      exact ⟨_,.next f m,by rw [Degree.q.plus];exact b,
        by rw [←Nat.add_assoc,(crossed ..).2,show production grow i false=[] from rfl,
          List.append_nil,d]⟩

def terminal (x : Row) (w : Word) :=
  let j := 3*w.length
  ∃ t, Station.Travel grow x w.length t ∧
    Event grow.size (data grow).length (Degree.q.after x t) true (skip j false) ∧
    launch 0 w+t+skip j false=2^(j+2)

theorem ends (r t : Nat) {w : Word} (a : true∉w) :
    terminal (Degree.localBoard r t w) w := by
  have l : limit 0 w+2≤Degree.k w.length r := by unfold Degree.k Degree.slot limit;omega
  obtain ⟨u,p,h,d⟩ := consumes a l (Degree.preserved r t w)
  rw [limit,Nat.zero_add] at l d h
  refine ⟨u,p,Station.Same.finish (p:=grow) h l,?_⟩
  rw [d,skip,Nat.pow_succ,Nat.pow_add,if_neg (by decide : ¬false=true)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
