import Rule30.CompassBellApertureSevenSoundPortMeetRace

/-! Which actual words are read after the original input runs out?
The first fully generated tape is the complete list of the physical
writes made by that side up to that command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def printed (m n : Nat) (z : Bool) (i : Nat) :=
  write (run (row m n) (scan (row m n) i)) z

def history (m n : Nat) (z : Bool) : Nat → List Bool
  | 0 => []
  | i+1 => history m n z i ++ printed m n z i

variable {m n i k j : Nat} {z : Bool}

theorem emit (h : j<m) (l : j<n) (z : Bool) :
    printed m n z (4*j)=[true,false] ∧ printed m n z (4*j+1)=[] ∧
    printed m n z (4*j+2)=[] ∧ printed m n z (4*j+3)=[] := by
  have r (q : Spool.Q) : printed m n z (4*j+delay q)=
      (if q=.a then [true,false] else []) := by
    have v : Valid m n j q := ⟨by omega,by omega,.inr ⟨h,l⟩⟩
    have a : j<rank z m n := by unfold rank;split <;> omega
    rw [printed,seen v,(correct v z).pair,show rank z m n-j=rank z m n-j-1+1 by omega]
    cases q <;> rfl
  exact ⟨r .a,r .b,r .c,r .d⟩

theorem written (h : j≤m) (l : j≤n) (z : Bool) :
    history m n z (4*j)=Spool.stack j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a,b,c,d⟩ := emit h l z
    rw [show 4*(j+1)=4*j+3+1 by omega,history,history,history,history,
      ih (by omega) (by omega),d,c,b,a,List.append_nil,List.append_nil,List.append_nil,Spool.stackMore]

theorem generated (h : j<m) (l : j<n) (g : rank z m n=2*j) :
    (source (rank z m n) (4*j)).tape=history m n z (4*j) ∧
    Reads (run (row m n) (date j)) z (history m n z (4*j)) ∧
    head (run (row m n) (date j)) z=some true ∧
    printed m n z (4*j)=[true,false] := by
  have e : (source (rank z m n) (4*j)).tape=history m n z (4*j) := by
    rw [lap (by omega),g,show 2*j-j=j by omega,written (by omega) (by omega)];rfl
  have u := full (m:=m) (n:=n) (i:=4*j) (by omega) (by omega) z
  dsimp only at u
  rw [stamp (by omega) (by omega)] at u
  refine ⟨e,by rw [←e];exact u.all,?_,(emit h l z).1⟩
  have a : 0<j := by unfold rank at g;split at g <;> omega
  rw [u.bit,e,written (by omega) (by omega)]
  cases j
  · omega
  rfl

theorem terminal (h : j≤m) (l : j≤n) (d : j=m ∨ j=n) :
    let x := run (row m n) (date j)
    done x=true ∧ run (row m n) (date j) 7=decide (m=j) ∧
    run (row m n) (date j) 16=decide (n=j) ∧
    (Sound.alarmBit.eventually (row m n) ↔ run (row m n) (date j) 7=false) := by
  have a : run (row m n) (date j) 7=decide (m=j) := zero h l false
  have b : run (row m n) (date j) 16=decide (n=j) := zero h l true
  have e : mode (run (row m n) (date j))=.a :=
    (pins (q:=.a) ⟨h,l,.inl rfl⟩).1
  refine ⟨?_,a,b,?_⟩
  · simp only [done,vacant,ready,e,show port false=7 by rfl,show port true=16 by rfl,a,b]
    rcases d with rfl | rfl <;> simp
  rw [exact,a,decide_eq_false_iff_not]
  omega

theorem armedLate (h : n<m) :
    let x := row m n
    scan x (4*n)=date n ∧
    (∀i<4*n,done (run x (scan x i))=false) ∧
    head (run x (date n)) true=none ∧ head (run x (date n)) false=some true ∧
    FirstLoss x (date n+66) := by
  have v : Valid m n n .a := ⟨by omega,by omega,.inl rfl⟩
  refine ⟨stamp (by omega) (by omega),?_,?_,?_,?_⟩
  · intro i l
    rw [done,Bool.or_eq_false_iff]
    constructor
    · exact Bool.eq_false_iff.mpr (fun e=>Nat.ne_of_lt (show i<4*m by omega)
        ((emptyAt (by omega)).mp ((full (m:=m) (n:=n) (i:=i) (by omega) (by omega) false).empty.mp e)))
    exact Bool.eq_false_iff.mpr (fun e=>Nat.ne_of_lt l
      ((emptyAt (by omega)).mp ((full (m:=m) (n:=n) (i:=i) (by omega) (by omega) true).empty.mp e)))
  · exact (correct v true).bit.trans (by simp [rank,Spool.state,Spool.tape,Spool.stack])
  · exact (correct v false).bit.trans (by
      rw [show rank false m n-n=m-n-1+1 by simp [rank];omega];rfl)
  rw [show date n+66=contact n+1 by unfold date contact;omega]
  exact broken h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
