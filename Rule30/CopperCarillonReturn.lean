import Rule30.CopperCarillonFinite

/-! The three decisions at offsets zero, ten and twenty each occupy the same physical cell. The local detector accepts exactly their conjunction at a trial. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

open Token
variable (s : Stream) (e : Row)

def post (j : Nat) := run (start s e) (period*(j+1))

theorem delivered (j : Nat) : Station (post s e j) (program s) (j+1)
    (datum (pair (store s (j+1)))) := by
  have t := (install.station (program s) initial e).each (j+1)
  rw [running,Nat.zero_add] at t
  exact t

theorem high (j : Nat) : post s e j 2=false ↔ store s (j+1)=hot := by
  rw [(Register.cells (delivered s e j).2).2.2,Bool.not_eq_false',mark]

theorem contact {j : Nat} (a : hit s j) :
    store s (j+1)=hot ∧ store s (j+11)=hot ∧ store s (j+21)=hot := by
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero a.1
  have b := (stored s n).mpr a.2.1.1
  have d := ((double s (n+2) 4 (by decide)).mpr ⟨rfl,(aligned s n).mpr a⟩).1
  refine ⟨?_,?_,by rw [show 8*n+21=8*(n+2)+4+1 by omega];exact d⟩
  · rw [rowAt _ _ _ (by decide),runGroup,a.2.1.1]
    rfl
  rw [show 8*n+11=8*(n+1)+3 by omega,rowAt _ _ _ (by decide),runGroup,b,Nat.mul_succ,
    show 8*n+8+2=8*n+10 by omega,a.2.2.1,a.2.1.2.1]
  rfl

theorem wire (j : Nat) (u : j%8=0) : listen (start s e) (date j) ↔
    post s e j 2=false ∧ post s e (j+10) 2=false ∧ post s e (j+20) 2=false := by
  rw [high,high,high]
  constructor
  · intro h
    obtain ⟨k,d,w⟩ := (exact _ _ _).mp h
    rw [clock,clock] at w
    rw [show j=k by omega]
    exact contact s d
  rintro ⟨_,_,b⟩
  apply (twiceAt _ _ _).mpr
  refine ⟨j+20,rfl,b,?_⟩
  rw [show j+20+2=j+20+1+1 from rfl,store,b,act,show (j+20+1)%8=5 by omega]
  rfl

end Rule30.Copper.Carillon
