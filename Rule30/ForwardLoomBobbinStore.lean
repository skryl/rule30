import Rule30.ForwardLoomBobbinLogic

namespace Rule30.ForwardLoom.Bobbin.Logic

open HiddenTile.Ivy.Fifo (Word line config)

/-- Independent records, with no padding or restriction on the length. -/
def tape : Word → Word
  | [] => []
  | a::v => bit a ++ tape v

def turn : Word → Word
  | [] => []
  | a::v => v++[!a]

def runBits (w : Word) : Nat → Word
  | 0 => w
  | n+1 => turn (runBits w n)

theorem append (u v : Word) : tape (u++v)=tape u++tape v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,tape,ih,tape,List.append_assoc]

theorem size (w : Word) : (tape w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [tape,List.length_append,ih,List.length_cons]
    have l : (bit b).length=5 := by cases b <;> rfl
    omega

theorem one (w : Word) : consume (tape w)=tape (turn w) := by
  cases w with
  | nil => rfl
  | cons a v =>
    rw [tape,turn,append,tape,tape,List.append_nil]
    cases a
    · exact popX _
    exact popY _

theorem storage (w : Word) (k : Nat) : line source (tape w) (5*k)=tape (runBits w k) := by
  induction k with
  | zero => rfl
  | succ n ih => rw [five,ih,one,runBits]

theorem rolling (w : Word) (k : Nat) : (runBits w k).length=w.length := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [runBits,←ih]
    cases runBits w n <;> simp [turn]

theorem chain (w : Word) (n k : Nat) :
    runBits w (n+k)=runBits (runBits w n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,runBits,ih,runBits]

theorem pass (u v : Word) :
    runBits (u++v) u.length=v++u.map (!·) := by
  induction u generalizing v with
  | nil => simp [runBits]
  | cons a u ih =>
    rw [List.length_cons,Nat.add_comm,chain,runBits,runBits,List.cons_append,turn,
        List.append_assoc,ih,List.map_cons,List.append_assoc,List.singleton_append]

theorem inverted (w : Word) : runBits w w.length=w.map (!·) := by
  simpa using pass w []

theorem returnBits (w : Word) :
    runBits w (w.length+w.length)=w := by
  rw [chain,inverted]
  have h := inverted (w.map (!·))
  rw [List.length_map] at h
  rw [h,List.map_map]
  simp [Function.comp_def]

theorem renew (w : Word) (k : Nat) :
    runBits w ((w.length+w.length)*k)=w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,chain,ih,returnBits]

theorem item (u v : Word) (a : Bool) (k : Nat) :
    let w := u++a::v
    line source (tape w) (5*((w.length+w.length)*k+u.length))=
      bit a++tape (v++u.map (!·)) := by
  dsimp only
  rw [storage,chain,renew,pass,List.cons_append,tape]

theorem reread (u v : Word) (a : Bool) (k : Nat) :
    let w := u++a::v
    line source (tape w) (5*((w.length+w.length)*k+w.length+u.length))=
      bit (!a)++tape (v.map (!·)++u) := by
  dsimp only
  rw [storage,chain _ _ u.length,chain,renew,inverted,List.map_append,List.map_cons]
  have l := pass (u.map (!·)) ((!a)::v.map (!·))
  rw [List.length_map,List.map_map] at l
  simp [Function.comp_def] at l
  rw [l,tape]

end Rule30.ForwardLoom.Bobbin.Logic
