import Rule30.QueueDialWakePop

/-! The evolving state consists of a rear width, the cyclic phase,
the occupied pair and its selected side, and the last answer. The
time in path indexes the orbit. The observer uses pulse arrivals,
rear sweeps and the first mismatch to make its decisions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

def path : Nat → Nat → Nat → Nat → Option Bool → Prop
  | 0,s,m,r,old =>
    Gauge.boot (Gauge.scale p w) w s (Gauge.scale p w) r ∧
    encounter p w (Gauge.scale p w) 0 m ∧ old=none
  | n+1,s,m,r,old =>
    ∃a i j u d c,path n a i j u ∧
      step p w a i u j (p.rules (Cursor.slot p n)) d m c r ∧
      old=some c ∧ s=a+d

theorem route (n s m r : Nat) (old : Option Bool) :
    path p w n s m r old ↔
      (∀i<n,flow p w i≠[]) ∧ s=Gauge.age p w n ∧ m=mark p w n ∧
        r=Gauge.rear p w n ∧ old=last p w n := by
  induction n generalizing s m r old with
  | zero =>
    rw [path,install,Gauge.scale,Gauge.loaded]
    simp [Gauge.age,Gauge.rear,Gauge.rank,last,show flow p w 0=w from rfl,
      and_comm,and_assoc,and_left_comm]
  | succ n ih =>
    constructor
    · rintro ⟨a,i,j,u,d,c,h,t,u',rfl⟩
      obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (ih _ _ _ _).mp h
      have f : flow p w n≠[] := by
        obtain ⟨_,_,⟨k,_,_,g,_⟩,_⟩ := t
        exact ((allowed p w n k).mp g).1
      obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
        cases y : flow p w n with
        | nil => contradiction
        | cons b v => exact ⟨b,v,rfl⟩
      obtain ⟨x,y,rfl,z⟩ := (advance p w n b v e _ _ _ _).mp t
      exact ⟨fun i l => Gauge.prior p w n f i (by omega),x,y,z,
        by rw [last,e];exact u'⟩
    rintro ⟨h,rfl,rfl,rfl,rfl⟩
    have f := h n (by omega)
    obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
      cases y : flow p w n with
      | nil => contradiction
      | cons b v => exact ⟨b,v,rfl⟩
    obtain ⟨d,k⟩ := Nat.exists_eq_add_of_le (show Gauge.age p w n≤Gauge.age p w (n+1)
      from Nat.le_trans (Nat.le_add_right _ _) (Chase.gap p w n))
    exact ⟨_,_,_,_,d,b,(ih _ _ _ _).mpr ⟨fun i l => h i (by omega),rfl,rfl,rfl,rfl⟩,
      (advance p w n b v e _ _ _ _).mpr ⟨k.symm,rfl,rfl,rfl⟩,by rw [last,e];rfl,k⟩

def alarm := ∃n s m r old,path p w n s m r old ∧ timeout p w s m old r

theorem exhausts : alarm p w ↔ ∃n,flow p w n=[] := by
  constructor
  · rintro ⟨n,s,m,r,old,g,z⟩
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := (route p w n _ _ _ _).mp g
    exact ⟨n,(expired p w n).mp z⟩
  intro e
  obtain ⟨n,t,h,z,g⟩ := (Chase.exhausted p w).mpr e
  obtain ⟨q,_,a,b,_⟩ := (Chase.route p w n _ _ _ _).mp g
  have f : flow p w n=[] := Classical.byContradiction fun k =>
    (Gauge.distinct (Gauge.rank p w n) (flow p w n)).mpr k (a.symm.trans b)
  exact ⟨n,_,_,_,_,(route p w n _ _ _ _).mpr ⟨q,rfl,rfl,rfl,rfl⟩,(expired p w n).mpr f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
