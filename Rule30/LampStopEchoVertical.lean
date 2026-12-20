import Rule30.LampStopEchoColumn

/-!
The detector observes the same site twice, 1,896 ticks apart.
All idle streams keep that period. Every finite input forces at
least one failure. Neither the count nor the anticipated arrival
date is an argument to the test.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option Elab.async false

variable {x : Row} {i j : Int} {w B t : Nat}

theorem followsClock (h : drop (western x) w=stock) (l : j+↑w≤ -23)
    (p : ∀u,∀k : Int,k≤j → u+12≤t → frame (Rule30.run x u) 12 (k-12)=Rule30.run x u (k-12)) :
    Rule30.run x t j=Rule30.run (reference w) t j := by
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    by_cases z : t<12
    · exact Rule30.light_cone (fun _ _ _=>sameWest h (by omega))
    have f := p (t-12) j (by omega) (by omega)
    have g := ih (t-12) (by omega) (j:=j-12) (by omega)
      (fun u k a b=>p u k (by omega) (by omega))
    have r := referenceStill w (t-12) (j-12)
    have q : frame (Rule30.run (reference w) (t-12)) 12 (j-12)=
        Rule30.run (reference w) (t-12) (j-12) :=
      Classical.byContradiction (fun u=>r (.inl u))
    rw [Ruler.frame,←Rule30.run_add,show t-12+12=t by omega,show j-12+↑(12 : Nat)=j by omega] at f q
    exact f.trans (g.trans q.symm)

theorem matched (a : Dormant x w) (j : Int) (l : j+↑w≤ -23) (t : Nat) :
    Rule30.run x t j=Rule30.run (reference w) t j := by
  apply followsClock a.2.2 l
  intro u k h _
  exact Classical.byContradiction (fun e=>quiet a (k-12) (by omega) u (.inl e))

theorem waiting (a : Armed x w B) (j : Int) (l : j+↑w≤ -538) (p : t<start B+12) :
    Rule30.run x t j=Rule30.run (reference w) t j := by
  apply followsClock a.2.2 (by omega)
  intro u k h _
  exact approach a (by omega) (by omega)

theorem noBreak (a : Dormant x w) (j : Int) (l : j+↑w≤ -23) (t : Nat) :
    ¬Break x j t := by
  rw [Break,matched a _ l,matched a _ l]
  exact referenceClock w j (by omega) t

theorem periodBreak (h : drop (western x) w=stock) (l : j+↑w≤ -1895)
    (b : Rule30.run x t j≠Rule30.run (reference w) t j) :
    ∃s,s+1896≤t ∧ Break x j s := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t<1896
    · exact False.elim (b (Rule30.light_cone (fun _ _ _=>sameWest h (by omega))))
    by_cases e : Break x j (t-1896)
    · exact ⟨t-1896,by omega,e⟩
    have q : Rule30.run x (t-1896) j≠Rule30.run (reference w) (t-1896) j := by
      intro p
      apply b
      have a : Rule30.run x (t-1896+1896) j=Rule30.run x (t-1896) j :=
        Classical.byContradiction e
      have c : Rule30.run (reference w) (t-1896+1896) j=Rule30.run (reference w) (t-1896) j :=
        Classical.byContradiction (referenceClock w j (by omega) _)
      rw [show t-1896+1896=t by omega] at a c
      exact a.trans (p.trans c.symm)
    obtain ⟨s,u,v⟩ := ih (t-1896) (by omega) q
    exact ⟨s,by omega,v⟩

theorem vertical (a : Armed x w B) (j : Int) (l : j+↑w≤ -1895) :
    ∃s,start B+12≤s+1896 ∧ Break x j s := by
  obtain ⟨t,v⟩ := rings a (j-25)
  obtain ⟨u,_,p⟩ := escape a.2.2 (by omega) v
  obtain ⟨s,_,f⟩ := periodBreak a.2.2 l p
  refine ⟨s,?_,f⟩
  apply Classical.byContradiction
  intro g
  apply f
  rw [waiting a j (by omega) (by omega),waiting a j (by omega) (by omega)]
  exact Classical.byContradiction (referenceClock w j (by omega) _)

theorem listen (m : Option Nat) :
    (∃s,Break (row m) (-1931) s) ↔ m.isSome=true := by
  cases m with
  | none =>
    constructor
    · rintro ⟨s,b⟩
      exact False.elim (b (clock _ _ (by decide)))
    intro q
    contradiction
  | some B =>
    obtain ⟨s,_,h⟩ := vertical (installed B) (-1931) (by decide)
    exact ⟨fun _=>rfl,fun _=>⟨s,h⟩⟩

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
