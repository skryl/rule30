import Rule30.CompassBellApertureSevenSoundSlotFamily

/-! A population test by actual cyclic tag exhaustion.
A normal pass over A^k D halves an even population. On an odd
population the terminal writes one extra zero. After the next
pass either the tape is empty or every remaining A copies. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (plus)
open SparseTag (Bits)

def A : Bits := [true,false,false,false]
def D : Bits := [false,false,true,false,false,false,false,false]
def B : Bits := [false]

def program : CTS.Program where
  size := 8
  positive := by decide
  rules j := if j.val=1 ∨ j.val=4 ∨ j.val=5 then A
    else if j.val=2 then D else if j.val=6 then B else []

abbrev State := CTS.Config program
def cfg (p : Nat) (w : Bits) : State := ⟨⟨p%8,by change p%8<8;omega⟩,w⟩
def step (s : State) := iterateSource CTS.next s
def group : Nat → Bits
  | 0 => []
  | n+1 => A++group n
def tape (k : Nat) := group k++D
def active (k : Nat) := cfg 0 (tape k)
def middle (k : Nat) := cfg 4 (group k++B)

theorem add (s : State) (m n : Nat) :
    step s (m+n)=step (step s m) n := plus ..

theorem join (m n : Nat) : group (m+n)=group m++group n := by
  induction m with
  | zero => simp [group]
  | succ m ih => rw [Nat.succ_add,group,ih,group,List.append_assoc]

theorem width (n : Nat) : (group n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [group,List.length_append,ih,show A.length=4 from rfl];omega

theorem size (k : Nat) : (tape k).length=4*k+8 := by
  rw [tape,List.length_append,width];rfl

theorem same {p q : Nat} (h : p%8=q%8) (w : Bits) : cfg p w=cfg q w := by
  unfold cfg
  congr 1
  exact Fin.ext h

theorem first (x : Bits) : step (cfg 0 (A++x)) 4=cfg 4 x := by
  simp [step,cfg,program,CTS.next,iterateSource,A];rfl

theorem second (x : Bits) : step (cfg 4 (A++x)) 4=cfg 0 (x++A) := by
  simp [step,cfg,program,CTS.next,iterateSource,A] <;> decide

theorem endEven (x : Bits) : step (cfg 0 (D++x)) 8=cfg 0 (x++D) := by
  simp [step,cfg,program,CTS.next,iterateSource,D] <;> decide

theorem endOdd (x : Bits) : step (cfg 4 (D++x)) 8=cfg 4 (x++B) := by
  simp [step,cfg,program,CTS.next,iterateSource,D,B];exact ⟨rfl,rfl⟩

theorem sweep (n : Nat) (x : Bits) :
    step (cfg 0 (group (2*n)++x)) (8*n)=cfg 0 (x++group n) := by
  induction n generalizing x with
  | zero => simp [group,step,iterateSource]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,group,group,List.append_assoc,List.append_assoc,
      show 8*(n+1)=4+(4+8*n) by omega,add,first,add,second,List.append_assoc,ih,group,List.append_assoc]

theorem even (n : Nat) :
    step (active (2*n)) (4*(2*n)+8)=active n := by
  rw [active,tape,show 4*(2*n)=8*n by omega,add,sweep,endEven];rfl

theorem odd (n : Nat) :
    step (active (2*n+1)) (4*(2*n+1)+8)=middle n := by
  rw [active,tape,show 4*(2*n+1)=8*n+4 by omega,
join,List.append_assoc,add,add,sweep]
  change step (step (cfg 0 ((A++D)++group n)) 4) 8=_
  rw [List.append_assoc,first,endOdd];rfl

theorem rescue (n : Nat) :
    step (middle (n+1)) (4*(n+1)+1)=
      cfg (if n%2=0 then 1 else 5) (group (n/2+1)) := by
  rw [middle,group,List.append_assoc,show 4*(n+1)=4+4*n by omega,add,add,second,List.append_assoc]
  obtain h|h : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  · rw [if_pos (by omega),h,show 4*(2*(n/2))=8*(n/2) by omega,sweep,
      show 2*(n/2)/2=n/2 by omega,List.append_assoc,group]
    rfl
  rw [if_neg (by omega),h,show 4*(2*(n/2)+1)=8*(n/2)+4 by omega,join,List.append_assoc,
    add,sweep,show (2*(n/2)+1)/2=n/2 by omega]
  change step (step (cfg 0 ((A++(B++A))++group (n/2))) 4) 1=_
  rw [List.append_assoc,first,List.append_assoc,group]
  rfl

theorem copy (p : Nat) (l : p%4=1) (x : Bits) :
    step (cfg p (A++x)) 4=cfg (p+4) (x++A) := by
  obtain h|h : p%8=1 ∨ p%8=5 := by omega
  · rw [same (q:=1) (by omega),same (p:=p+4) (q:=5) (by omega)]
    simp [step,cfg,program,CTS.next,iterateSource,A];rfl
  rw [same (q:=5) (by omega),same (p:=p+4) (q:=1) (by omega)]
  simp [step,cfg,program,CTS.next,iterateSource,A];exact ⟨rfl,by decide⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
