import Rule30.BobbinLogicReturnCallsSwitch

/-! A local contract for two independent programs, allowing infinite
state spaces. One program can make any number of internal calls
without consuming anything from its peer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open Drift (Sends)
set_option Elab.async false

structure Agent (right : Bool) (X : Type) where
  code : X → Tape
  next : X → Bool → X
  request : X → Bool → Option Call
  stored : ∀x,Stored right (code x)
  fires : ∀x b,Sends (path ⟨right,b⟩) (code x) (path ⟨right,b⟩)
    (attach right (request x b) (code (next x b)))

structure Config (X Y : Type) where
  origin : Bool
  call : Option Call
  left : X
  right : Y

variable {X Y : Type} (p : Agent false X) (q : Agent true Y)

def step (s : Config X Y) : Config X Y :=
  match s.call with
  | none => s
  | some ⟨false,b⟩ => ⟨false,p.request s.left b,p.next s.left b,s.right⟩
  | some ⟨true,b⟩ => ⟨true,q.request s.right b,s.left,q.next s.right b⟩

def loaded (s : Config X Y) : State :=
  ⟨0,attach s.origin s.call (p.code s.left++q.code s.right)⟩

def ticks (s : Config X Y) := s.call.elim 0 cost

theorem one (s : Config X Y) :
    turns (loaded p q s) (ticks s)=loaded p q (step p q s) := by
  rcases s with ⟨r,_|⟨_|_,b⟩,x,y⟩
  · rfl
  · have h := (p.fires x b).join (hold ⟨false,b⟩ (q.stored y))
    have e : attach false (p.request x b) (p.code (p.next x b))++q.code y =
        attach false (p.request x b) (p.code (p.next x b)++q.code y) := by
      cases p.request x b <;> simp [attach,List.append_assoc]
    rw [e] at h
    exact pass r h
  have h := (hold ⟨true,b⟩ (p.stored x)).join (q.fires y b)
  have e : p.code x++attach true (q.request y b) (q.code (q.next y b)) =
      attach true (q.request y b) (p.code x++q.code (q.next y b)) := by
    cases q.request y b <;> simp [attach,List.append_assoc]
  rw [e] at h
  exact pass r h

def run (s : Config X Y) : Nat → Config X Y
  | 0 => s
  | n+1 => step p q (run s n)

def elapsed (s : Config X Y) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed s n+ticks (run p q s n)

theorem exactRun (s : Config X Y) (n : Nat) :
    turns (loaded p q s) (elapsed p q s n)=loaded p q (run p q s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [elapsed,turns.add,ih,one,run]

def literal (s : Config X Y) := Energy.literal 0 (loaded p q s).ones

theorem installed (s : Config X Y) : scan 0 (literal p q s)=loaded p q s :=
  Energy.install _ _

theorem binary (s : Config X Y) (n : Nat) :
    let w := literal p q s
    Fifo.read w (stamp w (elapsed p q s n))=loaded p q (run p q s n) := by
  dsimp only
  rw [Fifo.exact,installed,exactRun]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
