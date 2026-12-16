import Rule30.DrumMirrorReset

/-! One complete reusable episode, including release and reset. The
controlled version accepts runtime writes with the same setup for all
triples. In the autonomous version a local lookup selects at most three
different commands to make those same writes occur naturally. -/
namespace Rule30.DrumMirror.Rail
open Packet
open Recurrent (frame frame_add frame_zero translate)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure Request where
  delay : Nat
  data : Fin 8

def blocks (r : Request) := 21+8*r.delay

def script (plain : Bool) (r : Request) :=
  incoming plain r.data++(coast++(copies hold (3*r.delay)++(leave++restore)))

def Ready (x : Row) (ys : List Nat) := Held x ys 26 initial

def advance (x : Row) (r : Request) := frame (go x (ports r.data)) (56+24*r.delay)

def read (x : Row) (r : Request) (i : Fin 3) :=
  frame (go x (ports r.data)) (23+24*r.delay+9*i.val) 6

variable {plain : Bool} {r : Request} {x : Row} {ys : List Nat}

theorem size (p : Bool) (r : Request) : (script p r).length=3*blocks r := by
  have e (n : Nat) : (copies hold n).length=8*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,List.length_append,ih,show hold.length=8 by rfl]
      omega
  have a : (incoming p r.data).length=7 := by cases p <;> rfl
  simp only [script,List.length_append,a,e,show coast.length=18 by rfl,
    show leave.length=23 by rfl,show restore.length=15 by rfl,blocks]
  omega

theorem Ready.store (h : Ready x (script plain r++ys)) :
    Held (frame (go x (ports r.data)) (18+24*r.delay)) ((leave++restore)++ys)
      28 (memory r.data) ∧ (plain=true → Source x (ports r.data)) := by
  unfold Ready script at h
  rw [List.append_assoc,List.append_assoc coast,List.append_assoc (copies _ _)] at h
  obtain ⟨a,g⟩ := h.through (trusted_in plain r.data) (enters plain r.data)
  have z := a.pass safe_coast (coasting r.data)
  have k := z.loop safe_hold (keeps r.data)
  rw [← frame_add,show coast.length+hold.length*(3*r.delay)=18+24*r.delay by
    rw [show coast.length=18 by rfl,show hold.length=8 by rfl];omega] at k
  exact ⟨k,g⟩

theorem Ready.deliver (h : Ready x (script plain r++ys)) (i : Fin 3) :
    read x r i=r.data.val.testBit i.val := by
  have e := h.store.1
  let seg := leave.take (turn i)
  have k : seg++leave.drop (turn i)=leave := List.take_append_drop _ _
  have ok : seg.all safe=true := by
    have u := safe_leave
    rw [← k,List.all_append,Bool.and_eq_true] at u
    exact u.1
  have l : seg.length=turn i := by
    rw [show seg=leave.take (turn i) by rfl,List.length_take,
      Nat.min_eq_left (by rw [show leave.length=23 by rfl];unfold turn;omega)]
  rw [← k,List.append_assoc,List.append_assoc] at e
  have z := e.see ok (releases r.data i).1
  rw [l,← frame_add,show 18+24*r.delay+turn i=23+24*r.delay+9*i.val by
    unfold turn;omega] at z
  exact z.trans (releases r.data i).2

theorem Ready.reset (h : Ready x (script plain r++ys)) : Ready (advance x r) ys := by
  have z := h.store.1.pass safe_restore (resets r.data)
  rw [← frame_add,show 18+24*r.delay+(leave++restore).length=56+24*r.delay by
    rw [show (leave++restore).length=38 by rfl];omega] at z
  exact z

theorem Source.atPort {bs : List (Option Bool)} {b : Bool}
    (h : Source x bs) (k : Nat) (e : bs[k]?=some (some b)) :
    run (frame x k) 8 6=b := by
  induction bs generalizing x k with
  | nil => simp at e
  | cons u bs ih =>
    rw [Source] at h
    cases k with
    | zero =>
      simp at e
      subst u
      rw [frame_zero]
      exact h.1
    | succ k =>
      have a := ih h.2 k (by simpa using e)
      rw [h.1.plain,← frame_add,Nat.add_comm 1] at a
      exact a

theorem Ready.supplied (h : Ready x (script true r++ys)) (i : Fin 3) :
    run x (39*i.val+8) (6-18*(i.val:Int))=r.data.val.testBit i.val := by
  have e : (ports r.data)[3*i.val]?=some (some (r.data.val.testBit i.val)) := by
    have g : ∀ w : Fin 8, ∀ a : Fin 3, (ports w)[3*a.val]?=some (some (w.val.testBit a.val)) :=
      by decide +kernel
    exact g _ _
  have z := (h.store.2 rfl).atPort _ e
  unfold frame at z
  rw [translate,← run_add] at z
  refine Eq.trans ?_ z
  congr 1 <;> omega

theorem Ready.ordinary (h : Ready x (script true r++ys)) : advance x r=frame x (3*blocks r) := by
  rw [advance,(h.store.2 rfl).plain,← frame_add,
    show (ports r.data).length=7 by rfl,show 7+(56+24*r.delay)=3*blocks r by unfold blocks;omega]

theorem Ready.arrival (h : Ready x (script true r++ys)) (i : Fin 3) :
    frame x (3*(lag r.delay+3*i.val)) 6=r.data.val.testBit i.val := by
  have e := h.deliver i
  rw [read,(h.store.2 rfl).plain,← frame_add,show (ports r.data).length=7 by rfl,
    show 7+(23+24*r.delay+9*i.val)=3*(lag r.delay+3*i.val) by unfold lag;omega] at e
  exact e

end Rule30.DrumMirror.Rail
