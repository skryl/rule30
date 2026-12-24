import Rule30.QueueDialOrbitMirror

/-! A live append uses records r, 2r, 4r. Reflect twice, first
about r or 2r, then about 4r. At empty entry use the next one
or two records directly. No record is awaited after completion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "root" => Beacon.code.row []

theorem next (s : Nat) (l : 0<s) (h : record root s) :
    first root (s+1) (s*2) := by
  obtain ⟨i,rfl⟩ := (records s l).mp h
  exact double i

theorem live (s r : Nat) (b : Bool) (u : Nat)
    (g : answer (packet root s)≠none) (y : first root s r) (p : 0<s) :
    burst root s b u ↔ u=s+r*(4+2*b.toNat) := by
  have l := y.1
  have a := next r (by omega) y.2.1
  have f := next _ (by omega : 0<r*2) a.2.1
  rw [burst,if_neg g]
  constructor
  · rintro ⟨i,j,k,z,e,d,c,h,v⟩
    obtain rfl := uniqueFirst _ _ i r e y
    obtain rfl := uniqueFirst _ _ j _ d a
    obtain rfl := uniqueFirst _ _ k _ c f
    rw [reflect] at h v
    cases b <;> simp at h ⊢ <;> omega
  intro e
  cases b
  · refine ⟨_,_,_,4*r-s,y,a,f,(reflect ..).mpr ?_,(reflect ..).mpr ?_⟩ <;>
      simp at e ⊢ <;> omega
  refine ⟨_,_,_,2*r-s,y,a,f,(reflect ..).mpr ?_,(reflect ..).mpr ?_⟩ <;>
    simp at e ⊢ <;> omega

theorem empty (s r : Nat) (b : Bool) (u : Nat)
    (g : answer (packet root s)=none) (e : s=r*2) (l : 0<s) :
    burst root s b u ↔ u=s+r*(4+2*b.toNat) := by
  have h : record root s := by
    rw [record]
    simp only [answer] at g
    split at g
    · contradiction
    split at g
    · assumption
    contradiction
  have a := next s l h
  have f := next _ (by omega : 0<s*2) a.2.1
  rw [burst,if_pos g]
  constructor
  · rintro ⟨q,y,z⟩
    obtain rfl := uniqueFirst _ _ q _ y a
    cases b
    · have := (reflect ..).mp z;simp;omega
    have := uniqueFirst _ _ u _ z f
    simp;omega
  intro k
  refine ⟨_,a,?_⟩
  cases b
  · exact (reflect ..).mpr (by simp at k;omega)
  simp at k;rw [show u=s*2*2 by omega];exact f

theorem appended (n : Nat) (v : Word) (b : Bool) (u : Nat) :
    burst root (release (3*n) v) b u ↔
      u=release (3*n) v+Pin.span (3*n) v*(4+2*b.toNat) := by
  have p : 0<release (3*n) v := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  cases v with
  | nil => exact empty _ _ _ _ (decode n []) (by simp [release,Pin.span,body]) p
  | cons c v =>
    exact live _ _ _ _ (by rw [decode];simp) (liveFirst _ _ _) p

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
