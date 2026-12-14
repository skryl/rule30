import Rule30.WatchVaultRead

/-!
A single cyclic rail reads, revises and stores the physical bit on
every pass. Waiting lengths and input masks may differ within a
cycle. The initial word may end in any finite suffix.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

def forever (cs : List Cmd) (x : Nat) := Loop.source (program cs) x
def rounds (cs : List Cmd) (n : Nat) := n*duration cs
def offset (cs : List Cmd) (n : Nat) := n*travel cs

def state (cs : List Cmd) (s : Slot) : Nat → Slot
  | 0 => s
  | n+1 => compute cs (state cs s n)
def data (cs : List Cmd) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => result (program cs) (data cs x n)

variable {cs : List Cmd} {x : Nat} {s : Slot}

theorem fixed (pos : cs≠[]) :
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤duration cs+travel cs+2^(2*duration cs) ∧
      ∀ (x : Code Nat) (w : List Bool),
        (Loop.code (program cs) a p gt x).row w=forever cs (x w) :=
  Loop.fixed ((bounded cs).2.2 pos) (bounded cs).1
    (execute cs (initial false) (encoded false 0).1).1

theorem again (pos : cs≠[]) (h : s.pattern.has x) (n : Nat) :
    (state cs s n).pattern.has (data cs x n) ∧
    frame (forever cs x) (rounds cs n) (offset cs n)=forever cs (data cs x n) := by
  induction n with
  | zero => simp [rounds,offset,state,data,h,reset]
  | succ n ih =>
    obtain ⟨a,b⟩ := execute cs _ ih.1
    rw [rounds,offset] at ih
    rw [rounds,offset,Nat.succ_mul,Nat.succ_mul,←frames,ih.2]
    exact ⟨b,Loop.restore ((bounded cs).2.2 pos) a⟩

theorem stored (pos : cs≠[]) (h : s.pattern.has x) (n : Nat) :
    Stored (frame (forever cs x) (rounds cs n) (offset cs n)) (state cs s n).bit := by
  obtain ⟨u,v⟩ := again pos h n
  rw [v]
  exact (state cs s n).stored u (Loop.loop (program cs))

theorem recurring (h : s.pattern.has x) (us vs : List Cmd) (c : Cmd) (n : Nat) :
    let cs := us++c::vs
    let t := rounds cs n+duration us
    let w := offset cs n+travel us
    Record (frame (forever cs x) t w) c (compute us (state cs s n)).bit := by
  let xs := us++c::vs
  have pos : xs≠[] := by simp [xs]
  obtain ⟨u,v⟩ := again pos h n
  have r := visits u us vs c (Loop.loop (program xs))
  have k : source (program xs) (Loop.loop (program xs)) (data xs x n)=
      forever xs (data xs x n) := by
    rw [source,Loop.close ((bounded xs).2.2 pos)]
    rfl
  dsimp only at r ⊢
  rw [k,←v,frames] at r
  exact r

def looping (c : Cmd) (x : Nat) := forever [c] x

theorem each (h : s.pattern.has x) (c : Cmd) (n : Nat) :
    Record (frame (looping c x) (n*c.ticks) (n*c.span)) c (state [c] s n).bit := by
  have a := recurring h [] [] c n
  have e : duration []=0 ∧ travel []=0 := ⟨rfl,rfl⟩
  simpa only [List.nil_append,compute,looping,rounds,offset,(sizes c []).1,(sizes c []).2,
    e.1,e.2,Nat.add_zero] using a

end Rule30.Watched.Control.Motion.Vault
