import Rule30.CompassQueueFlareSpoolLane

/-! The timing circuit does not receive an answer, input or width. After the fixed startup, sites 2, 9 and 10 determine all subsequent waits. Site 2 alone reports the alarm. The separate tape observer uses the width, pair index and one additional moving pin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

def relevant (k : Nat) (b : Bool) (r : Nat) := r≤k ∨ b=false

structure Sync (f : Nat → Row) (k : Nat) (b : Bool) (s : Nat) : Prop where
  stop : b=true → Hit (line0 f) (date k)
  go : b=false → Quiet (line0 f)
  read : ∀ r,0<r → s≤r → relevant k b r →
    late f r (k-r)=b ∧ late f r 0=(b && decide (k=r))
  front : ∀ r,s<r → relevant k b r → early f r (k-r)=b

def delay (f : Nat → Row) (t : Nat) :=
  if line0 f t then
    if f t 10 || f (t-24) 9 then 548 else 15
  else 24

def contact (f : Nat → Row) : Nat → Nat
  | 0 => 583
  | j+1 => contact f j+delay f (contact f j)

def observe (f : Nat → Row) (n j t : Nat) : Cfg :=
  let p := j/2
  let q := limit n-(p+1)
  if line0 f t then
    single n p (!(f t (line q)) && !(f (t-24) 9))
  else if line0 f (t-1) then
    pair n p (f t (point q) && !(f t 9))
  else low []

def sample (f : Nat → Row) (n j : Nat) := observe f n j (contact f j)
def path (n : Nat) (b : Bool) := run (if b then yes (limit n) else bare)

variable {n p j r k s : Nat} {b : Bool} {f : Nat → Row}

theorem sync (n : Nat) (b : Bool) : Sync (path n b) (limit n) b 0 := by
  cases b
  · refine ⟨(fun h => by cases h),fun _ => Mill.Socket.neutral,?_,?_⟩
    · intro r _ _ _
      exact (negative r (limit n-r)).2
    exact fun r _ _ => (negative r (limit n-r)).1
  refine ⟨fun _ => Drift.Scan.signal _,(fun h => by cases h),?_,?_⟩
  · intro r l _ p
    have g := p.resolve_right (by decide)
    have v := (positive l g).2
    rw [show decide (limit n-r=0)=decide (limit n=r) by simp only [decide_eq_decide];omega] at v
    exact v
  exact fun _ l p => (positive l (p.resolve_right (by decide))).1

theorem Sync.clean (h : Sync f k b s) {t : Nat} (l : relevant k b r) (g : t≤testAt r) :
    line0 f t=clock t := by
  cases b
  · exact h.go rfl t
  have u := l.resolve_right (by decide)
  exact (h.stop rfl).1 _ (by unfold testAt date at *;omega)

theorem Sync.levels (h : Sync f k b s) (g : relevant k b r) :
    line0 f (start r-1)=true ∧ line0 f (start r)=false ∧ line0 f (testAt r)=true := by
  rw [h.clean g (by unfold start testAt;omega),h.clean g (by unfold start testAt;omega),
    h.clean g (Nat.le_refl _)]
  rw [show start r-1=11*(52*r)+10 by unfold start;omega,
    show start r=11*(52*r)+11 by unfold start;omega,
    show testAt r=11*(52*r)+35 by unfold testAt;omega,
    Mill.Socket.cycle,Mill.Socket.cycle,Mill.Socket.cycle]
  decide

theorem Sync.after_start (h : Sync f k b s) (g : relevant k b r) :
    start r+delay f (start r)=testAt r := by
  rw [delay,(h.levels g).2.1,if_neg (by decide)]
  unfold start testAt;omega

theorem Sync.after_second (h : Sync f k b s) (a : 0<r) (w : s≤r) (g : relevant k b r) :
    testAt r+delay f (testAt r)=if b && decide (k=r) then date k else start (r+1) := by
  have v := (h.read r a w g).2
  have z : (f (testAt r) 10 || f (testAt r-24) 9)=(!late f r 0) := by
    rw [show testAt r-24=start r by unfold start testAt;omega,late,brief,
      show line 0=10 by decide]
    cases f (testAt r) 10 <;> cases f (start r) 9 <;> rfl
  rw [delay,(h.levels g).2.2,if_pos rfl,z,v]
  cases b
  · simp [start,testAt];omega
  by_cases e : k=r
  · subst k
    simp [date,testAt];omega
  simp [e,start,testAt];omega

theorem Sync.at_pair (h : Sync f (limit n) b 0) (l : openAt n b p) :
    contact f (2*p)=start (p+1) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have e : relevant (limit n) b (p+1) := l.imp_left (by omega)
    rw [show 2*(p+1)=2*p+1+1 by omega,contact,contact,ih (l.imp_left (by omega)),
      h.after_start e,h.after_second (by omega : 0<p+1) (Nat.zero_le _) e,
      if_neg (by simp only [Bool.and_eq_true,decide_eq_true_eq];rcases l with d|d <;> simp_all <;> omega)]

theorem Sync.at_single (h : Sync f (limit n) b 0) (l : openAt n b p) :
    contact f (2*p+1)=testAt (p+1) := by
  rw [contact,h.at_pair l,h.after_start (l.imp_left (by omega))]

theorem Sync.at_empty (h : Sync f (limit n) true 0) :
    contact f (2*limit n)=date (limit n) := by
  have p : openAt n true (limit n-1) := Or.inl (by unfold limit;omega)
  rw [show 2*limit n=2*(limit n-1)+1+1 by unfold limit;omega,contact,h.at_single p,
    show limit n-1+1=limit n by unfold limit;omega,
    h.after_second (by unfold limit;omega : 0<limit n) (Nat.zero_le _) (.inl (Nat.le_refl _)),
    if_pos (by simp)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
