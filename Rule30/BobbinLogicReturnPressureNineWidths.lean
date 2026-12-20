import Rule30.BobbinLogicReturnPressureNineWalk

/-! The widths admitting a walk of a given length form at most one
residue class. For each accepted width, every larger member of its
class is accepted and uses the same sequence of control words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
set_option Elab.async false
set_option maxRecDepth 16000

def accepts (s : Cut) : Nat → Nat → Prop
  | 0,m => fits s m
  | n+1,m => enabled s ∧ reach s.start m=choice s ∧
      accepts (step s) n (retained s.start m)

theorem presented {s : Cut} {n m : Nat} (h : accepts s n m) : fits s m := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [accepts] at h
    rw [fits,h.2.1]
    exact (location _ _).1

def later (s : Cut) : Nat → Cut
  | 0 => s
  | n+1 => later (step s) n

def result (s : Cut) : Nat → Nat → Nat
  | 0,m => m
  | n+1,m => result (step s) n (retained s.start m)

theorem follows {s : Cut} {n m : Nat} (h : accepts s n m) :
    Walk s n (later s n) ∧
    turns (bank s m) (9*n) = bank (later s n) (result s n m) := by
  induction n generalizing s m with
  | zero => exact ⟨Walk.nil _,rfl⟩
  | succ n ih =>
    rw [accepts] at h
    obtain ⟨a,b,c⟩ := h
    obtain ⟨j,r⟩ := ih c
    have k : turns (bank s m) 9=bank (step s) (retained s.start m) := run a b
    exact ⟨Walk.cons a j,by rw [Nat.mul_succ,Nat.add_comm,turns.add,k,r,later,result]⟩

theorem lock {s : Cut} {n x y : Nat} (u : accepts s n x) (v : accepts s n y)
    (h : x≤y) : ∃d,y=x+5^(n+1)*d := by
  induction n generalizing s x y with
  | zero =>
    have a := (distance s.start x).2.1
    have b := (distance s.start y).2.1
    rw [presented u] at a
    rw [presented v] at b
    exact ⟨(y-x)/5,by change y=x+5*((y-x)/5);omega⟩
  | succ n ih =>
    rw [accepts] at u v
    have a := (distance s.start x).1
    have b := (distance s.start y).1
    rw [u.2.1] at a
    rw [v.2.1] at b
    let z := (y-x)/25
    have g : y=25*z+x := by unfold z;omega
    have r : retained s.start y=5*z+retained s.start x := by
      rw [g,(divide s.start z x).2]
    obtain ⟨d,f⟩ := ih u.2.2 v.2.2 (by omega)
    refine ⟨d,?_⟩
    rw [Nat.pow_succ (5:Nat) (n+1),Nat.mul_comm (5^(n+1)) 5,Nat.mul_assoc]
    omega

theorem extend {s : Cut} {n x : Nat} (u : accepts s n x) (d : Nat) :
    accepts s n (x+5^(n+1)*d) ∧ result s n (x+5^(n+1)*d)=result s n x+5*d := by
  induction n generalizing s x with
  | zero =>
    rw [Nat.pow_one]
    refine ⟨?_,rfl⟩
    have z := (distance s.start x).2.1
    rw [presented u] at z
    apply Fin.ext
    rw [(distance _ _).2.1]
    omega
  | succ n ih =>
    rw [accepts] at u
    let q := 5^n*d
    have g : x+5^(n+1+1)*d=25*q+x := by
      unfold q
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (5^n) 5,Nat.mul_comm _ 5,
        Nat.mul_assoc 5,Nat.mul_assoc 5]
      omega
    have f : 5*q+retained s.start x=retained s.start x+5^(n+1)*d := by
      unfold q
      rw [Nat.pow_succ,Nat.mul_comm (5^n) 5,Nat.mul_assoc]
      omega
    have a := ih u.2.2
    rw [g,accepts,result,result,(divide _ _ _).1,(divide _ _ _).2,f]
    exact ⟨⟨u.1,u.2.1,a.1⟩,a.2⟩

theorem widths {s : Cut} {n x y : Nat} (u : accepts s n x) (h : x≤y) :
    accepts s n y ↔ ∃d,y=x+5^(n+1)*d := by
  constructor
  · exact fun v => lock u v h
  rintro ⟨d,rfl⟩
  exact (extend u d).1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
