import Rule30.CopperGuardFarDeadline

/-! The light-cone and single-cell intervention obstructions are
unconditional. They do not assume any long waiting example. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {f : Test} {x E : Row} {q a i : Int} {t : Nat}

theorem counterfeit (o : Observable f) (e : Tail E x) (g : f x t) (q i : Int) :
    ∃y a, Input E q y a ∧ FirstLow y a 0 ∧ a+3+↑t<i ∧
      Input E q (veto y a) a ∧ ¬Low (veto y a) a 0 ∧ f y t ∧ f (veto y a) t := by
  obtain ⟨j,w⟩ := o x t g
  obtain ⟨d,u,v,l⟩ := place q (min i j-↑t-6)
  obtain ⟨r,s,z,b⟩ := change (i:=j) (t:=t) (a:=d) e (by omega)
  obtain ⟨p,m⟩ := release d x
  obtain ⟨p',m'⟩ := inhibited p m.1
  exact ⟨_,d,⟨p,u,v,r⟩,m,by omega,⟨p',u,v,s⟩,m',w _ z,w _ b⟩

def AtContact (E : Row) (q i : Int) (f : Test) :=
  ∀x a, Input E q x a → ∀t, f x t →
    ∃k,Low x a k ∧ i+11*↑k≤a+3+↑t

theorem noContact (o : Observable f) (s : AtContact E q i f) (e : Tail E x) :
    ¬f x t := by
  intro g
  obtain ⟨y,d,p,_,l,_,_,u,_⟩ := counterfeit o e g q i
  obtain ⟨k,_,h⟩ := s y d p t u
  omega

def Vetoes (E : Row) (q : Int) (f : Test) :=
  ∀x a, Input E q x a → FirstLow x a 0 → ∀t, f x t → ¬f (veto x a) t

theorem noVeto (o : Observable f) (s : Vetoes E q f) (e : Tail E x) :
    ¬f x t := by
  intro g
  obtain ⟨y,d,p,l,_,_,_,u,v⟩ := counterfeit o e g q 0
  exact s y d p l t u v

end Rule30.Copper.GuardFar
