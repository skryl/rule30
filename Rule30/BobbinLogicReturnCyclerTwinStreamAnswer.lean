import Rule30.BobbinLogicReturnCyclerTwinStreamRelease

/-! A short program can select exhaustion independently for
each of the five entering phases. The checks use a finite time
for reaching an empty or invariant region. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def safe (p d : Digit) : Bool :=
  (p==0 && d.val<3) || (p==1 && d==2) || (p==4 && d != 3)

theorem stays {p : Digit} {w : Tape} (h : w.all (safe p)=true) :
    (send p w).write=p ∧ (send p w).ones.all (safe p)=true ∧
    ((send p w).ones=[] → w=[]) := by
  induction w with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons d w ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have j := (show ∀p d : Digit,safe p d=true →
        Fifo.next p d=p ∧ (put p d).all (safe p)=true ∧ put p d≠[] by decide) p d h.1
    have k := ih h.2
    rw [send.cons,j.1]
    refine ⟨k.1,?_,?_⟩
    · simp only [pre,List.all_append,j.2.1,k.2.1,Bool.and_self]
    · intro g
      exact False.elim (j.2.2 (List.append_eq_nil_iff.mp g).1)

theorem live {p : Digit} {w : Tape} (h : w.all (safe p)=true) (g : w≠[]) :
    ¬drains ⟨p,w⟩ := by
  rintro ⟨n,e⟩
  induction n generalizing w with
  | zero => exact g e
  | succ n ih =>
    rw [Nat.add_comm n 1,turns.add] at e
    have z := stays h
    have k : turns ⟨p,w⟩ 1=⟨p,(send p w).ones⟩ := congrArg (fun q => State.mk q _) z.1
    rw [k] at e
    exact ih z.2.1 (fun f => g (z.2.2 f)) e

def route : Bool → Bool → Bool → Bool → Bool → Tape
  | false,false,false,false,false => [0,2,1]
  | false,false,false,false,true => [2,3,4]
  | false,false,false,true,false => [1,0,1]
  | false,false,false,true,true => [0,2,3,1]
  | false,false,true,false,false => [2]
  | false,false,true,false,true => [1,3,4]
  | false,false,true,true,false => [2,2]
  | false,false,true,true,true => [2,1,3,3]
  | false,true,false,false,false => [0,1]
  | false,true,false,false,true => [0,3,1,2]
  | false,true,false,true,false => [1,1]
  | false,true,false,true,true => [2,1,1,3,3]
  | false,true,true,false,false => [0,2]
  | false,true,true,false,true => [2,2,0,1,3]
  | false,true,true,true,false => [0]
  | false,true,true,true,true => [1,0,3,1,1]
  | true,false,false,false,false => [0,4]
  | true,false,false,false,true => [4,3,3]
  | true,false,false,true,false => [2,4]
  | true,false,false,true,true => [0,2,3]
  | true,false,true,false,false => [1,4,3]
  | true,false,true,false,true => [0,2,2,3]
  | true,false,true,true,false => [0,0,4,0]
  | true,false,true,true,true => [3,1,0,3]
  | true,true,false,false,false => [2,1,3]
  | true,true,false,false,true => [1,3,3]
  | true,true,false,true,false => [1,4,0,2]
  | true,true,false,true,true => [1,0,3]
  | true,true,true,false,false => [2,3]
  | true,true,true,false,true => [2,2,2,3,4]
  | true,true,true,true,false => [0,0,0,4]
  | true,true,true,true,true => []

def answer (f : Digit → Bool) := route (f 0) (f 1) (f 2) (f 3) (f 4)

def get (a b c d e : Bool) (p : Digit) :=
  if p=0 then a else if p=1 then b else if p=2 then c else if p=3 then d else e

def agrees (b : Bool) (s : State) : Bool :=
  if b then s.ones.isEmpty else !s.ones.isEmpty && s.ones.all (safe s.write)

theorem certify {b : Bool} {p : Digit} {w : Tape} (h : agrees b ⟨p,w⟩=true) :
    drains ⟨p,w⟩ ↔ b=true := by
  cases b
  · have i : (!w.isEmpty)=true ∧ w.all (safe p)=true := by
      simpa only [agrees,Bool.false_eq_true,if_false,Bool.and_eq_true,
        Bool.not_eq_true] using h
    have j : w≠[] := by intro e;subst w;exact Bool.false_ne_true i.1
    simp [live i.2 j]
  · have z : w=[] := by simpa [agrees] using h
    exact ⟨fun _ => rfl,fun _ => ⟨0,z⟩⟩

def test (b : Bool) : Nat → Digit → Tape → Bool
  | 0,p,w => agrees b ⟨p,w⟩
  | n+1,p,w => agrees b ⟨p,w⟩ ||
      match Exact.sendFast p w with
      | ⟨q,v⟩ => test b n q v

theorem sound {b : Bool} (n : Nat) {p : Digit} {w : Tape} (h : test b n p w=true) :
    drains ⟨p,w⟩ ↔ b=true := by
  induction n generalizing p w with
  | zero => exact certify h
  | succ n ih =>
    rw [test,Exact.sendFast.eq,Bool.or_eq_true] at h
    rcases h with h|h
    · exact certify h
    · rw [Depth.drop _ 1]
      change drains (send p w) ↔ _
      cases e : send p w with
      | mk q v =>
        rw [e] at h
        exact ih h

theorem table (a b c d e : Bool) (p : Digit) :
    test (get a b c d e p) 8 p (route a b c d e)=true := by
  decide +revert +kernel

theorem succeeds (f : Digit → Bool) (p : Digit) :
    drains ⟨p,answer f⟩ ↔ f p=true := by
  have i := table (f 0) (f 1) (f 2) (f 3) (f 4) p
  have j : get (f 0) (f 1) (f 2) (f 3) (f 4) p=f p := by
    rcases (show ∀p : Digit,p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 by decide) p with
      rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [j] at i
  exact sound 8 i

theorem decides (f : Digit → Bool) (v w : Word) :
    (∃n,line source (boot (answer f) v w) n=[]) ↔
      f (phase ((execute (tally v) w).1+(execute (tally v) w).2))=true := by
  rw [drainsIff,result,succeeds,size,tallyRun]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
