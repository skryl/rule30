import Rule30.QueueDialFreshDelete

/-! A complete front operation. The old marker reads one finite state and passes the command on at once. The new marker clocks its own deletion and then starts any append. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

def move (s a : Nat) (old : Option Bool) (r : Nat) (rule : Word)
    (d m : Nat) (c : Bool) (r' : Nat) :=
  read p w s a old=some c ∧ (a<m ∧ station p w s m) ∧
    ∃x y,Wake.wait p w m s (beats c) x ∧
      Gauge.push r (if c then rule else []) y r' ∧ d=x+y

theorem advance (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (d m : Nat) (c : Bool) (r' : Nat) :
    move p w (Gauge.age p w n) (mark p w n) (Wake.last p w n) (Gauge.rear p w n)
        (p.rules (Cursor.slot p n)) d m c r' ↔
      Gauge.age p w n+d=Gauge.age p w (n+1) ∧ m=mark p w (n+1) ∧ c=b ∧
        r'=Gauge.rear p w (n+1) := by
  have f := Wake.advance p w n b v e d (Wake.point p w n) c r'
  rw [move,result,target p w n b v e m,e,List.head?_cons,Option.some.injEq]
  constructor
  · rintro ⟨rfl,rfl,x,y,l,j,k⟩
    have h := (pop p w n _ _ e x).mp l
    have u := f.mp ⟨x,y,(Wake.popped p w n _ _ e _ _ _).mpr ⟨rfl,rfl,h⟩,j,k⟩
    exact ⟨u.1,rfl,rfl,u.2.2.2⟩
  rintro ⟨t,rfl,rfl,h⟩
  obtain ⟨x,y,l,j,k⟩ := f.mpr ⟨t,rfl,rfl,h⟩
  have u := ((Wake.popped p w n _ _ e _ _ _).mp l).2.2
  exact ⟨rfl,rfl,x,y,(pop p w n _ _ e _).mpr u,j,k⟩

def path : Nat → Nat → Nat → Nat → Option Bool → Prop
  | 0,s,m,r,old =>
    Gauge.boot (Gauge.scale p w) w s (Gauge.scale p w) r ∧
    Wake.encounter p w (Gauge.scale p w) 0 m ∧ old=none
  | n+1,s,m,r,old =>
    ∃a i j u d c,path n a i j u ∧
      move p w a i u j (p.rules (Cursor.slot p n)) d m c r ∧
      old=some c ∧ s=a+d

theorem route (n s m r : Nat) (old : Option Bool) :
    path p w n s m r old ↔
      (∀i<n,flow p w i≠[]) ∧ s=Gauge.age p w n ∧ m=mark p w n ∧
        r=Gauge.rear p w n ∧ old=Wake.last p w n := by
  induction n generalizing s m r old with
  | zero => exact Wake.route p w 0 s m r old
  | succ n ih =>
    constructor
    · rintro ⟨a,i,j,u,d,c,h,t,u',rfl⟩
      obtain ⟨g,rfl,rfl,rfl,rfl⟩ := (ih _ _ _ _).mp h
      have f : flow p w n≠[] := by
        intro z
        have y := t.1
        rw [result,z] at y
        contradiction
      obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
        cases y : flow p w n with
        | nil => contradiction
        | cons b v => exact ⟨b,v,rfl⟩
      obtain ⟨x,y,rfl,z⟩ := (advance p w n b v e _ _ _ _).mp t
      exact ⟨fun i l => Gauge.prior p w n f i (by omega),x,y,z,
        by rw [Wake.last,e];exact u'⟩
    rintro ⟨h,rfl,rfl,rfl,rfl⟩
    have f := h n (by omega)
    obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
      cases y : flow p w n with
      | nil => contradiction
      | cons b v => exact ⟨b,v,rfl⟩
    obtain ⟨d,k⟩ := Nat.exists_eq_add_of_le (show Gauge.age p w n≤Gauge.age p w (n+1)
      from Nat.le_trans (Nat.le_add_right _ _) (Chase.gap p w n))
    exact ⟨_,_,_,_,d,b,(ih _ _ _ _).mpr ⟨fun i l => h i (by omega),rfl,rfl,rfl,rfl⟩,
      (advance p w n _ _ e _ _ _ _).mpr ⟨k.symm,rfl,rfl,rfl⟩,by rw [Wake.last,e];rfl,k⟩

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
