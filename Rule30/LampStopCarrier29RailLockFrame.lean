import Rule30.LampStopCarrier29RailLockBits
import Rule30.Ruler

/-! A finite column transition checked directly on the original Rule 30 orbit. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

def port (x : Row) (i : Int) (t : Nat) : Bool × Bool :=
  (frame x t i,frame x t i || frame x t (i+1))

def read (s : Face) (t : Nat) := (s.high.testBit t,s.any.testBit t)

structure Seen (x : Row) (i : Int) (s : Face) : Prop where
  bound : ∀t≥58,read s t=(false,false)
  shows : ∀t,port x i t=read s (t%58)

def Cyclic (x : Row) (i : Int) := ∀t,frame x (t+58) i=frame x t i
def Short (x : Row) (i : Int) := ∀t,port x i (t+29)=port x i t
def Strip (x : Row) (i : Int) (w : Nat) := ∀j<w,Cyclic x (i-1-↑j)

variable {x : Row} {i : Int} {s : Face} {w t : Nat}

theorem update (x : Row) (i : Int) (t : Nat) :
    frame x (t+1) (i-1)=(frame x t (i-1) ^^ (port x i t).2) := by
  simp only [frame,run,step,localRule,port]
  rw [show i-1+↑(t+1:Nat)=i+↑t by omega,show i+↑t-1=i-1+↑t by omega,
    show i+↑t+1=i+1+↑t by omega]

theorem Seen.predicts (q : Seen x i s) (l : t≤58) :
    frame x t (i-1)=predict s (x (i-1)) t := by
  induction t with
  | zero => rw [base,Ruler.origin]
  | succ t ih =>
    rw [update,q.shows,Nat.mod_eq_of_lt (by omega : t<58),ih (by omega),tick s _ (by omega)]
    rfl

theorem Seen.closed (q : Seen x i s) (e : Cyclic x (i-1)) : wraps s=true := by
  rw [close s (x (i-1)),←q.predicts (by decide)]
  simpa only [Nat.zero_add,Ruler.origin] using e 0

theorem Seen.output (q : Seen x i s) (e : Cyclic x (i-1)) :
    Seen x (i-1) (next s (x (i-1))) := by
  constructor
  · intro j h
    have a := congrArg Prod.fst (q.bound j h)
    change s.high.testBit j=false at a
    simp only [read,next,raw,Nat.testBit_or,Nat.testBit_and,mask,
      Nat.testBit_two_pow_sub_one,decide_eq_false (by omega : ¬j<58),Bool.and_false,a]
    rfl
  intro j
  have u : ∀t,frame x t (i-1)=frame x (t%58) (i-1) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases a : t<58
      · rw [Nat.mod_eq_of_lt a]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 58≤t)
      rw [Nat.add_comm 58,e,ih m (by omega),Nat.add_mod_right]
  have b := congrArg Prod.fst (q.shows j)
  change frame x j i=s.high.testBit (j%58) at b
  have f : j%58<58 := by omega
  simp only [read,next,port,Nat.testBit_or,Int.sub_add_cancel,b,forward _ _ f]
  rw [u j,q.predicts (by omega : j%58≤58)]

theorem Seen.long (q : Seen x i s) (f : reduced s=false) : ¬Short x i := by
  intro e
  have a (t : Nat) (l : t<29) : read s (t+29)=read s t := by
    have r := e t
    rw [q.shows,q.shows,Nat.mod_eq_of_lt (by omega : t+29<58),
      Nat.mod_eq_of_lt (by omega : t<58)] at r
    exact r
  have h := doubleOf s.high (fun j z => congrArg Prod.fst (q.bound j z))
    (fun j z => congrArg Prod.fst (a j z))
  have m := doubleOf s.any (fun j z => congrArg Prod.snd (q.bound j z))
    (fun j z => congrArg Prod.snd (a j z))
  rw [reduced,h,m] at f
  contradiction

theorem Strip.first (s : Strip x i (w+1)) : Cyclic x (i-1) := by
  simpa using s 0 (by omega)

theorem Strip.tail (s : Strip x i (w+1)) : Strip x (i-1) w := by
  intro j h
  rw [show i-1-1-↑j=i-1-↑(j+1:Nat) by omega]
  exact s _ (by omega)

theorem Strip.suffix (a : Strip x i w) (l : t≤w) : Strip x (i-↑t) (w-t) := by
  intro j g
  rw [show i-↑t-1-↑j=i-1-↑(t+j:Nat) by omega]
  exact a _ (by omega)

end Rule30.LampStop.Carrier29.RailLock
