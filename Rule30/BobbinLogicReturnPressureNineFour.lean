import Rule30.BobbinLogicReturnPressureNineWidths

/-! Four autonomous applications of the packet rule with a 134-letter
initial controller. Its descendants have lengths 68, 28, 10 and zero.
The width theorem describes exactly which populations follow this walk. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
open Drift (Sends)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

def edge (s t : Cut) (j : Site) :=
  slot j=s.stop ∧ slot t.start=target s.start ∧ t.stop=target j ∧
  Sends (trace j) s.control ((trace s.start).tail++[cursor t.start]) t.control

theorem traverse {s t : Cut} {j : Site} (w : edge s t j) :
    enabled s ∧ choice s=j ∧ step s=t := by
  obtain ⟨a,b,d,f⟩ := w
  have h : link s.control s.start j t.start := ⟨b,f.1⟩
  obtain ⟨u,v⟩ := forced a h
  have z : step s=t := by
    have e : (step s).control=t.control := by
      change below s.control (trace (choice s))=_
      rw [u,f.2]
    have g : (step s).stop=t.stop := by
      change target (choice s)=_
      rw [u,d]
    exact (show ∀x y : Cut,x.start=y.start → x.stop=y.stop → x.control=y.control → x=y by
      rintro ⟨i,j,k⟩ ⟨l,m,n⟩ rfl rfl rfl; rfl) _ _ v g e
  exact ⟨by rw [enabled,u,z];exact h,u,z⟩

namespace Four

def c0 : Cut := ⟨11,1,[3,4,0,1,2,0,0,1,1,4,2,4,2,0,1,2,1,0,1,2,0,3,1,3,4,3,4,2,1,2,2,1,0,1,0,1,1,1,0,0,1,2,3,3,4,4,2,4,1,4,4,1,1,4,0,1,1,0,1,1,1,1,4,1,2,4,1,4,1,2,2,4,1,4,1,2,4,4,1,4,4,0,2,0,3,4,3,4,2,4,2,1,0,0,4,4,1,0,4,4,0,4,4,4,4,4,0,2,4,0,2,2,4,4,2,0,3,1,0,4,3,4,2,2,0,4,2,1,2,0,2,0,0,0]⟩
def c1 : Cut := ⟨16,4,[3,1,1,4,0,0,3,3,4,3,4,3,4,3,4,2,0,4,1,2,1,4,2,4,3,1,1,0,1,0,1,1,0,2,1,0,2,4,3,2,4,2,1,4,3,4,0,3,4,4,1,1,0,0,2,4,4,3,1,4,1,0,0,2,0,0,0,1]⟩
def c2 : Cut := ⟨14,2,[3,3,4,4,1,3,3,4,2,2,2,4,2,2,0,0,2,4,0,4,1,4,1,0,4,3,2,0]⟩
def c3 : Cut := ⟨2,0,[3,4,0,4,3,3,4,3,1,1]⟩
def c4 : Cut := ⟨0,0,[]⟩

theorem e0 : edge c0 c1 16 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  apply Reel.sound
  decide +kernel

theorem e1 : edge c1 c2 14 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  apply Reel.sound
  decide +kernel

theorem e2 : edge c2 c3 22 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  apply Reel.sound
  decide +kernel

theorem e3 : edge c3 c4 0 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  apply Reel.sound
  decide +kernel

theorem valid : accepts c0 4 2730 ∧ later c0 4=c4 ∧ result c0 4 2730=5 := by
  obtain ⟨a,u,f⟩ := traverse e0
  obtain ⟨b,v,g⟩ := traverse e1
  obtain ⟨c,w,h⟩ := traverse e2
  obtain ⟨d,z,k⟩ := traverse e3
  have r0 : reach c0.start 2730=16 ∧ retained c0.start 2730=548 := divide c0.start 109 5
  have r1 : reach c1.start 548=14 ∧ retained c1.start 548=108 := divide c1.start 21 23
  have r2 : reach c2.start 108=22 ∧ retained c2.start 108=23 := divide c2.start 4 8
  have r3 : reach c3.start 23=0 ∧ retained c3.start 23=5 := ⟨rfl,rfl⟩
  simp only [accepts,later,result,f,g,h,k,a,b,c,d,u,v,w,z,r0.1,r0.2,r1.1,r1.2,
    r2.1,r2.2,r3.1,r3.2,true_and,and_self]
  exact ⟨rfl,True.intro⟩

theorem exactWidths (n : Nat) :
    accepts c0 4 n ↔ ∃d,n=2730+3125*d := by
  by_cases l : 2730≤n
  · exact widths valid.1 l
  constructor
  · intro u
    obtain ⟨d,h⟩ := lock u valid.1 (by omega)
    change 2730=n+3125*d at h
    omega
  rintro ⟨d,h⟩
  omega

theorem source (n : Nat) :
    turns (bank c0 (2730+3125*n)) 36=bank c4 (5+5*n) := by
  obtain ⟨u,v⟩ := Nine.extend valid.1 n
  have a := (follows u).2
  rw [valid.2.1,v,valid.2.2] at a
  exact a

def tape (n : Nat) := Energy.literal (cursor c0.start) (bank c0 (2730+3125*n)).ones

theorem binary (n : Nat) :
    Fifo.read (tape n) (Fifo.stamp (tape n) 36)=bank c4 (5+5*n) := by
  rw [Fifo.exact,tape,Energy.install]
  exact source n

end Four
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
