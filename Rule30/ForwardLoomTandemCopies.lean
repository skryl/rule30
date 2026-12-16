import Rule30.ForwardLoomTandemPulse

/-! The mixed branches accumulate unboundedly many further 0001
records. Their first copy remains behind the unread data, followed
by each later issue in order. -/
namespace Rule30.ForwardLoom.Tandem
open Seam

variable {b c : Bool} (h : b≠c)
include h

theorem through (d j : Nat) :
    Prefix ([false,b,false,c]++Rejoin.series d j) true (1+j) := by
  have p : Prefix [false,b,false,c] true 1 := by
    cases b <;> cases c <;> first | contradiction | exact continueTag _ _ rfl
  rw [Rejoin.series,←List.append_assoc]
  exact (p.waiting d).ones j

theorem physical (d j : Nat) (v : Word) :
    returned (run (input b c (Rejoin.series d j++true::v)) (660+40*d+20*j))=loop := by
  let s := trial b c
  have p : (b && c)=false := by cases b <;> cases c <;> first | contradiction | rfl
  have z : s.hit=false := by cases b <;> cases c <;> first | contradiction | rfl
  have f := (complete s z).2
  rw [show s.phase=true by cases b <;> cases c <;> first | contradiction | rfl] at f
  obtain ⟨x,g,a⟩ := (Rejoin.many d j).resume f
  obtain ⟨y,l,u⟩ := lock (true::v) x true g
  obtain ⟨m,_,_,t,w⟩ := enabled (script v) l (sensor v)
  rw [show 660+40*d+20*j=640+(20*(Rejoin.series d j).length+20) by
    simp [Rejoin.series,zeros];omega,run_add,(clear _ _ _ p).eq]
  change returned (run (machine _ (state s)) _)=_
  rw [run_add,(a _).eq,show (20:Nat)=4+16 by rfl,run_add,u.eq,restBits,t.eq,w]

theorem further (d j : Nat) (v : Word) :
    let u := [false,b,false,c]++Rejoin.series d j
    let w := Rejoin.series d j++true::v
    let t := age (sourceWord b c w) u (1+j)
    let X := run (input b c w) (660+40*d+20*j)
    returned X=loop ∧ returned X=issued (after (source b c w) (t+1)) ∧
      after (source b c w) (t+4)=entry true v (1+j+1) := by
  have e := through h d j
  have r := (e.path (true::v)).same
  dsimp only
  rw [physical h,source,sourceWord,←List.append_assoc,combine,combine _ (age _ _ _),r]
  exact ⟨rfl,rfl,(occupied v _).same⟩

end Rule30.ForwardLoom.Tandem
