import Rule30.LampStopBorrowRoute

/-!
Any finite diagonal word can precede the same periodic clock. Recovering
the left half-row from this clock absorbs one arbitrary earlier digit in
18 inverse steps. Thus the resulting western period and phase are fixed,
independent of the supplied word.
-/
namespace Rule30.LampStop.Borrow.Drum
open Diagonal (Digit Tape takeBack undo)
open Diagonal.Packets (recover inward)
open Diagonal.Sections (drop)

def pulse (t : Nat) : Digit := (decide (t%3=2),decide (t%3=2))

private def glyph (r : Nat) : Digit := match r with
  | 0 | 1 | 6 | 10 | 14 => (true,true)
  | 2 | 4 | 15 | 16 => (true,false)
  | 5 | 8 | 9 | 11 | 13 => (false,true)
  | _ => (false,false)

/-- After four inverse steps the clock follows this 18-step cycle. -/
def stage (r : Nat) : Tape := fun t => glyph ((r+12*t)%18)

theorem period (r : Nat) : stage (r+18)=stage r := by
  funext t
  simp only [stage]
  congr 1
  omega

private theorem reduce (r t : Nat) : stage r t=stage (r%18) (t%3) := by
  simp only [stage]
  congr 1
  omega

private theorem inward_at (u : Tape) (t : Nat) :
    inward u t=takeBack (u (t+1)) (u t) := by
  rw [inward,drop,Nat.add_comm 1,undo]

private theorem check : ∀(r : Fin 18) (t : Fin 3),
    takeBack (stage r.val (t.val+1)) (stage r.val t.val)=stage (r.val+1) t.val := by
  decide +kernel

theorem turn (r : Nat) : inward (stage r)=stage (r+1) := by
  funext t
  rw [inward_at]
  have e : stage r (t+1)=stage (r%18) (t%3+1) := by
    simp only [stage];congr 1;omega
  have f : stage (r+1) t=stage (r%18+1) (t%3) := by
    simp only [stage];congr 1;omega
  rw [e,reduce r t,f]
  exact check ⟨r%18,by omega⟩ ⟨t%3,by omega⟩

theorem recover_stage (r : Nat) : recover (stage 0) r=stage r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [recover,ih,turn]

theorem shifts (u : Tape) (n r : Nat) : recover u (n+r)=recover (recover u n) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc,recover,ih,recover]

theorem agree {u v : Tape} {s : Nat} (h : ∀t,s≤t → u t=v t)
    (r t : Nat) (l : s≤t) : recover u r t=recover v r t := by
  induction r generalizing t with
  | zero => exact h t l
  | succ r ih =>
    rw [recover,recover,inward_at,inward_at,ih _ (by omega),ih _ (by omega)]

private theorem probe {u : Tape} (h : ∀t,u t=u (t%3)) (r t : Nat) :
    recover u r t=recover u r (t%3) := by
  induction r generalizing t with
  | zero => exact h t
  | succ r ih =>
    rw [recover,inward_at,inward_at,ih t,ih (t+1),ih (t%3+1),
      show (t%3+1)%3=(t+1)%3 by omega]

theorem start : recover pulse 4=stage 0 := by
  have h : ∀t : Fin 3, recover pulse 4 t.val=stage 0 t.val := by decide +kernel
  funext t
  have p (i : Nat) : pulse i=pulse (i%3) := by simp [pulse]
  rw [probe p 4 t,reduce 0 t]
  exact h ⟨t%3,by omega⟩

private def drive (t : Nat) (q : Digit) : Nat → Digit
  | 0 => q
  | i+1 => takeBack (stage i (t+1)) (drive t q i)

private theorem drive_check : ∀ (t : Fin 3) (a b : Bool),
    drive t.val (a,b) 18=stage 0 t.val := by decide +kernel

private theorem driven {u : Tape} {s : Nat} (h : ∀t,s+1≤t → u t=stage 0 t)
    (r : Nat) : recover u r s=drive s (u s) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [recover,inward_at,agree h _ (s+1) (by omega),recover_stage,ih,drive]

theorem absorb {u : Tape} {s : Nat} (h : ∀t,s+1≤t → u t=stage 0 t) :
    ∀t,s≤t → recover u 18 t=stage 0 t := by
  intro t l
  by_cases b : t=s
  · subst t
    have f (r : Nat) : drive s (u s) r=drive (s%3) (u s) r := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [drive,drive,ih]
        have a : stage r (s+1)=stage r (s%3+1) := by
          simp only [stage];congr 1;omega
        rw [a]
    rw [driven h,f,reduce 0 s]
    exact drive_check ⟨s%3,by omega⟩ (u s).1 (u s).2
  rw [agree h _ _ (by omega),recover_stage]
  exact congrFun (period 0) t

def depth (n : Nat) := 4+18*n

theorem converge {u : Tape} {s : Nat} (h : ∀t,s≤t → u t=pulse t) :
    recover u (depth s)=stage 0 := by
  have p (n : Nat) (l : n≤s) : ∀t,s-n≤t → recover u (depth n) t=stage 0 t := by
    induction n with
    | zero =>
      intro t e
      unfold depth
      rw [agree h _ _ (by omega),start]
    | succ n ih =>
      intro t e
      rw [show depth (n+1)=depth n+18 by unfold depth;omega,shifts]
      exact absorb (s:=s-(n+1)) (fun i v => ih (by omega) i (by omega)) t e
  funext t
  exact p s (by omega) t (by omega)

end Rule30.LampStop.Borrow.Drum
