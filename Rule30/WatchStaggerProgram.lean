import Rule30.WatchStaggerCount
import Rule30.WatchStaggerDecoder

/-!
At equality the receiver loads a binary digit according to the
physical count decision. The next NAND operates on that digit
and an actual controller cell.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

def program (r : Nat) (cs : List Nat) := plan (commands (10*r))++(send++plan cs)
def start (d r x : Nat) (cs : List Nat) := launchBits (program r cs) (pack d x)
def launchPair (d r x : Nat) (cs : List Nat) := start (d+8) (r+8) x cs

private theorem word_add (r k : Nat) :
    plan (commands (r+k))=plan (commands r)++plan (commands k) := by
  induction r with
  | zero => rw [Nat.zero_add];rfl
  | succ r ih =>
    have f (n : Nat) : plan (commands (n+1))=op 2++plan (commands n) := by
      rw [commands,List.replicate_succ,plan,List.flatMap_cons];rfl
    rw [Nat.succ_add,f,f,ih,List.append_assoc]

variable {x y d r n k : Nat} {a b c u v : Bool}

theorem paired (p : safe (10*n) (pack (k+n) x)=true)
    (q : go (10*n) (pack (k+n) x)=pack k y) (r : Nat) (cs : List Nat) :
    Gap (start (k+n) (n+r) x cs) (30*n) (start k r y cs) := by
  rw [←permitted] at p
  have g := execute p (program r cs)
  rw [time,show 3*(10*n)=30*n by omega] at g
  rw [start,start,←q,program,Nat.mul_add,word_add,List.append_assoc]
  exact g

theorem checkpoint (h : Has x a b c) (n k r : Nat) (cs : List Nat) :
    Gap (launchPair (k+n) (n+r) x cs) (stamp n)
      (start k r (after (acquired x) n) cs) := by
  obtain ⟨p,q⟩ := h.drain n k
  rw [show k+n+8=k+(n+8) by omega] at p q
  rw [launchPair,show k+n+8=k+(n+8) by omega,show n+r+8=n+8+r by omega,
    show stamp n=30*(n+8) by unfold stamp;omega]
  exact paired p q _ _

theorem Word.close (h : Word x a u v) (n : Nat) (cs : List Nat) :
    let z := after x n
    let b := if a then Quarter.second u v n else Quarter.first u n
    Held (output z) b ∧ Gap (start n n x cs) (30*n+88) (input cs (output z)) := by
  obtain ⟨p,q⟩ := h.drain n 0
  have t := paired p q 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨e,f⟩ := (h.advance n).decode cs
  exact ⟨e,t.trans f⟩

def answer (a b c : Bool) (d : Nat) :=
  if a then Quarter.second (!b) (!c) d else Quarter.first (!b) d

theorem arrive (h : Has x a b c) (d : Nat) (cs : List Nat) :
    let z := after (acquired x) d
    Held (output z) (answer a b c d) ∧
      Gap (launchPair d d x cs) (stamp d+88) (input cs (output z)) := by
  have t := checkpoint h d 0 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨e,f⟩ := (h.begin.2.advance d).decode cs
  exact ⟨e,t.trans f⟩

theorem inputs (h : Has x a b c) (d r : Nat) (cs : List Nat) :
    let s := launchPair d r x cs
    s (97+↑(12*d))=a ∧ s (99+↑(12*d))=b ∧ s (112+↑(12*d))=c := by
  have e (i : Nat) : launchPair d r x cs (1+↑(12*(d+8)+i))=x.testBit i := by
    rw [launchPair,start,launchBits,Control.right,←Nat.testBit_shiftRight,extract]
  obtain ⟨l,m,w,_⟩ := h.bits
  dsimp only
  rw [show (97:Int)+↑(12*d)=1+↑(12*(d+8)+0) by omega,
    show (99:Int)+↑(12*d)=1+↑(12*(d+8)+2) by omega,
    show (112:Int)+↑(12*d)=1+↑(12*(d+8)+15) by omega,e,e,e,l,m,w]
  exact ⟨rfl,rfl,rfl⟩

theorem values (h : Has x a b c) (n k : Nat) (cs : List Nat) :
    let s := launchPair (k+n) (k+n) x cs
    let z := run s (stamp n)
    Depth z k ∧ z (marker k)=a ∧ z (lowSite k)=Quarter.first (!b) n ∧
      z (highSite k a)=Quarter.second (!b) (!c) n ∧ z (choice k)=answer a b c n := by
  have t := checkpoint h n k k cs
  rw [Nat.add_comm n k] at t
  dsimp only
  rw [t.eq]
  exact (h.begin.2.advance n).values (k:=k) (Control.right _ _)

theorem use (h : Has x a b c) (d : Nat) (m : Bool) (cs : List Nat) :
    let s := launchPair d d x (packet (.nand m)++cs)
    let z := run s (stamp d)
    let t := stamp d+88
    z 1=a ∧ z 36=(if z 1 then z (highSite 0 a) else z 23) ∧
    run s t 2=z 36 ∧ run s t (-5)=m ∧
    run s (t+100) 2=(!(run s t 2 && run s t (-5))) ∧
    Gap s (t+100) (input cs (update (.nand m) (output (after (acquired x) d)))) := by
  obtain ⟨j,k⟩ := arrive h d (packet (.nand m)++cs)
  obtain ⟨p,q⟩ := apply_instruction (.nand m) cs j rfl
  have w := values h d 0 (packet (.nand m)++cs)
  rw [Nat.zero_add] at w
  obtain ⟨_,l,r,f,g⟩ := w
  change run _ _ 1=a at l
  change run _ _ 23=_ at r
  change run _ _ 36=_ at g
  dsimp only
  rw [l,r,f,g,(k.trans q).eq,k.eq,data,stored _ j,stored _ p]
  exact ⟨rfl,rfl,rfl,rfl,rfl,k.trans q⟩

end Rule30.Watched.Control.Twelve.Stagger
