import Rule30.ForwardLoomBeaconResult

/-! One sweep consumes the entire current tape. A repeating
triple-aligned segment can be certified once for all exponents. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon (program)
open Beacon.Source (State cfg atStep add)
open Rotor.Front.Pair.Compass.Pulse (Word)

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w++copies w n

def write (p : Nat) (b : Bool) : Word :=
  if b then program.rules ⟨p%3,by change p%3<3;omega⟩ else []

def outputs : Nat → Word → Word
  | _,[] => []
  | p,b::w => write p b++outputs (p+1) w

def sweep (s : State) := atStep s s.tape.length

def batch (p : Nat) (a b : Word) (n : Nat) := cfg p (a++copies b n)

theorem join (w : Word) (k n : Nat) : copies w (k+n)=copies w k++copies w n := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem group (w : Word) (k n : Nat) : copies w (k*n)=copies (copies w k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show k*(n+1)=k+k*n by rw [Nat.mul_succ,Nat.add_comm],join,ih,copies]

theorem size (w : Word) (n : Nat) : (copies w n).length=w.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem same {p q : Nat} (e : p%3=q%3) (w : Word) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  apply Fin.ext
  exact e

theorem one (p : Nat) (b : Bool) (v : Word) :
    CTS.next (cfg p (b::v))=cfg (p+1) (v++write p b) := by
  have q : (p%3+1)%3=(p+1)%3 := by omega
  cases b <;> simp [CTS.next,cfg,program,write,q]

theorem play (p : Nat) (w v : Word) :
    atStep (cfg p (w++v)) w.length=cfg (p+w.length) (v++outputs p w) := by
  induction w generalizing p v with
  | nil => simp [outputs];rfl
  | cons b w ih =>
    rw [List.length_cons,List.cons_append,show w.length+1=1+w.length by omega,add]
    change atStep (CTS.next (cfg p (b::(w++v)))) _=_
    rw [one,List.append_assoc,ih,outputs,List.append_assoc,Nat.add_assoc]

theorem repeatPass (p : Nat) (b w : Word) (n : Nat) (h : (p+b.length)%3=p%3) :
    atStep (cfg p (copies b n++w)) (copies b n).length=cfg p (w++copies (outputs p b) n) := by
  induction n generalizing w with
  | zero => simp [copies];rfl
  | succ n ih =>
    rw [copies,List.append_assoc,List.length_append,add,play,same h,
      List.append_assoc,ih,copies,List.append_assoc]

theorem stride {p q : Nat} {a b c d : Word} (n : Nat)
    (h : (p+a.length)%3=q%3) (e : (q+b.length)%3=q%3)
    (u : outputs p a=c) (v : outputs q b=d) :
    sweep (batch p a b n)=batch q c d n := by
  change atStep (cfg p (a++copies b n)) (a++copies b n).length=_
  rw [List.length_append,add,play,same h,repeatPass _ _ _ _ e,u,v]
  rfl

theorem divide {p q : Nat} {a b c d : Word} (n : Nat)
    (h : (p+a.length)%3=q%3) (e : (q+(copies b 3).length)%3=q%3)
    (u : outputs p a=c) (v : outputs q (copies b 3)=d) :
    sweep (batch p a b (3*n))=batch q c d n := by
  rw [batch,group]
  exact stride n h e u v

def bits (s : String) := s.toList.map (fun c => c=='1')
def segment (p : Nat) (a b : String) := batch p (bits a) (bits b)

end Rule30.ForwardLoom.Orchard
