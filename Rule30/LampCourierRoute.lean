import Rule30.LampCourierPlan

/-!
Join at complete rows. Each diagnostic copy changes one cell at
a time. All intervening updates are ordinary Rule 30.
-/
namespace Rule30.Quick.LampCourier
open LampHop (readyGo atBit write Command command)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def initial (a : Bool) := row (seed a)
def one (a b : Bool) := LampHop.set (run (initial a) 21) 25 b
def two (a b c : Bool) := LampHop.set (run (one a b) 514) 331 c
def three (a b c d : Bool) := LampHop.set (run (two a b c) 7177) 4514 d

private theorem travel {x t : Nat} {u : Row} (h : Ready x)
    (p : run u t=row x) (n k : Nat) :
    run u (t+8*n+k)=run (row (LampHop.go x n)) k := by
  rw [run_add,run_add,p,h.round,LampHop.go_eq]

variable (a b c d : Bool)

theorem source : Command (run (initial a) 1) 1 (!a) := by
  obtain ⟨h,g,p,_⟩ := low a false false
  exact command h (Or.inl rfl) g p

theorem launch : run (initial a) 21=run (row (firstBase a)) 5 := by
  exact travel (low a false false).1 (t:=0) rfl 2 5

theorem first : run (initial a) 20 25=true ∧ run (initial a) 21 25=(!a) := by
  obtain ⟨h,_,_,p,q,_⟩ := low a false false
  rw [launch,show run (initial a) 20=run (row (firstBase a)) 4 from
    travel h (t:=0) rfl 2 4]
  exact ⟨(atBit (readyGo h 2) (show 4<8 by decide) 24).trans p,
    (atBit (readyGo h 2) (show 5<8 by decide) 24).trans q⟩

theorem firstJoin : Ready (firstNext a b) ∧ run (one a b) 3=row (firstNext a b) := by
  obtain ⟨h,_,_,_,_,s,r,_⟩ := low a b false
  rw [one,launch]
  exact ⟨r,write (readyGo h 2) (by decide) s⟩

theorem receiver : Command (run (one a b) 188) 1 (!b) := by
  obtain ⟨_,_,_,_,_,_,h,g,p,_⟩ := low a b false
  rw [show 188=3+8*23+1 by decide,travel h (firstJoin a b).2]
  exact command (readyGo h 23) (Or.inl rfl) g p

theorem middle : run (one a b) 514=run (row (secondBase a b)) 7 :=
  travel (firstJoin a b).1 (firstJoin a b).2 63 7

theorem second : run (one a b) 514 331=(!b) := by
  obtain ⟨_,_,_,_,_,_,h,_,_,p,_⟩ := low a b false
  rw [middle]
  exact (atBit (readyGo h 63) (show 7<8 by decide) 330).trans p

theorem secondJoin : Ready (secondNext a b c) ∧ run (two a b c) 1=row (secondNext a b c) := by
  obtain ⟨_,_,_,_,_,_,h,_,_,_,s,r,_⟩ := low a b c
  rw [two,middle]
  exact ⟨r,write (readyGo h 63) (by decide) s⟩

theorem operation :
    Pace.Computes (run (two a b c) 2658) ∧ Pace.answer (run (two a b c) 2658)=c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,p,m,_⟩ := low a b c
  rw [show 2658=1+8*332+1 by decide,travel h (secondJoin a b c).2]
  refine ⟨Pace.computes p,(Pace.read p).2.2.trans ((Pace.update p).symm.trans ?_)⟩
  rw [p.1.update]
  change (!mark (instruction a b c))=c
  rw [m,Bool.not_not]

theorem late : run (two a b c) 7177=row (thirdBase a b c) :=
  travel (secondJoin a b c).1 (secondJoin a b c).2 897 0

theorem third : run (two a b c) 7177 4514=(!c) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_,_,p⟩ := low a b c
  rw [late]
  exact (atBit (readyGo h 897) (show 0<8 by decide) 4513).trans p

theorem thirdJoin : Ready (thirdNext a b c d) ∧ run (three a b c d) 8=row (thirdNext a b c d) := by
  obtain ⟨s,r⟩ := safeThird a b c d
  rw [three,late]
  exact ⟨r,write (readyGo (secondJoin a b c).1 897) (by decide) s⟩

theorem finish : Ready (finalBase a b c d) ∧
    run (three a b c d) 31926=run (row (finalBase a b c d)) 6 := by
  obtain ⟨h,r⟩ := thirdJoin a b c d
  exact ⟨readyGo h 3989,travel h r 3989 6⟩

end Rule30.Quick.LampCourier
