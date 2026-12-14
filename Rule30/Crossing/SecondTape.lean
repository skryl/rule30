import Rule30.Crossing.SecondControl

/-!
The left field has period fourteen and returns at displacement
eighty after fifty ticks. Consecutive 010 markers advance by four
cells, so a single inverse instruction needs at most 294 additional
cells before the same phase of this field resumes.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def ground : Row := fun i => (0x2197 : Nat).testBit (i%14).toNat
def stop (n : Nat) : Int := -294*n

theorem periodic (i : Int) : ground (i-14) = ground i := by
  rw [ground,ground,show (i-14)%14=i%14 by omega]

private theorem shift1 (i : Int) : Sync.slide ground 1 i = ground (i+10) := by
  have p : ∀ j : Fin 14, Sync.slide ground 1 j.val = ground (j.val+10) := by
    decide +kernel
  have q := p ⟨(i%14).toNat,by omega⟩
  rw [Sync.one] at q ⊢
  unfold ground at *
  simpa only [show ((↑(i%14).toNat:Int)%14) = i%14 by omega,
    show ((↑(i%14).toNat:Int)+1)%14=(i+1)%14 by omega,
    show ((↑(i%14).toNat:Int)+2)%14=(i+2)%14 by omega,
    show ((↑(i%14).toNat:Int)+10)%14=(i+10)%14 by omega] using q

theorem phase (t : Nat) (i : Int) : Sync.slide ground t i = ground (i+10*t) := by
  induction t generalizing i with
  | zero => simp [Sync.start]
  | succ t ih =>
    rw [show Sync.slide ground (t+1)=Sync.slide (Sync.slide ground t) 1 from combine _ _ _,
      Sync.one,ih,ih,ih,show i+1+10*t=i+10*t+1 by omega,
      show i+2+10*t=i+10*t+2 by omega,← Sync.one,shift1]
    congr 1;omega

private theorem mark (n k : Nat) :
    Sync.Mark (Sync.slide ground (k+1)) (stop (n+1)+7+4*k) := by
  unfold Sync.Mark
  rw [phase,phase,phase]
  unfold ground stop
  simp only [show (-294*↑(n+1)+7+4*↑k+10*(↑(k+1):Int))%14=3 by omega,
    show (-294*↑(n+1)+7+4*↑k+1+10*(↑(k+1):Int))%14=4 by omega,
    show (-294*↑(n+1)+7+4*↑k+2+10*(↑(k+1):Int))%14=5 by omega]
  decide

private theorem recover (x : Row) (n t : Nat)
    (h : Sync.Strip (Sync.slide ground t) (Sync.slide ground t) (Sync.slide x t)
      (stop (n+1)) (stop (n+1)+7+4*t)) : Same x ground (stop (n+1)) := by
  induction t with
  | zero =>
    rw [Sync.start,Sync.start] at h
    exact fun i hi => (h.same i (by omega)).symm
  | succ k ih =>
    have e := h.shrink (k:=stop (n+1)+7+4*k+3) (by omega)
    have p := mark n k
    rw [show Sync.slide ground (k+1)=Sync.slide (Sync.slide ground k) 1 from combine _ _ _] at e p
    rw [show Sync.slide x (k+1)=Sync.slide (Sync.slide x k) 1 from combine _ _ _] at e
    exact ih (Sync.undo e p (by omega))

theorem shield {x : Row} {a b : Bool} {n : Nat}
    (h : Same ((command a b).turn x) ground (stop n)) : Same x ground (stop (n+1)) := by
  apply recover x n 50
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i hi
  have e := h (i+80) (by unfold stop at *;omega)
  rw [Connect.turn_eq,atSite] at e
  change Sync.slide x 50 (-80+(i+80))=_ at e
  rw [show -80+(i+80)=i by omega] at e
  rw [phase,e,ground,ground,show (i+10*(↑(50:Nat):Int))%14=(i+80)%14 by omega]

def tape : List Pair → Row
  | [] => ground
  | p::ps => (command p.1 p.2).load (tape ps)

theorem supply {x : Row} {ps : List Pair} {a b : Bool}
    (h : Same x (tape ((a,b)::ps)) 0) :
    (command a b).Present x ∧ Same ((command a b).turn x) (tape ps) 0 := by
  obtain ⟨p,q⟩ := Banks.loaded (safe a b) (tape ps)
  have cmd := Op.Present.other p (y:=x) h
  exact ⟨cmd,fun i hi => (safe a b cmd h i hi).trans (q i hi)⟩

theorem fixed (ps : List Pair) : Same (tape ps) ground (stop ps.length) := by
  induction ps with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have q := (supply (x:=tape ((a,b)::ps)) (a:=a) (b:=b) (ps:=ps) (fun _ _ => rfl)).2
    exact shield (a:=a) (b:=b) (fun i hi => (q i (by unfold stop at hi;omega)).trans (ih i hi))

def seed (s : Pair) (ps : List Pair) : Row := fun i =>
  if i < 0 then tape ps i else (Switch.packet s.1 s.2).testBit i.toNat

theorem fixed_tails (s : Pair) (ps : List Pair) :
    (∀ i : Int, i < stop ps.length →
      seed s ps (i-14) = seed s ps i ∧ seed s ps i = ground i) ∧
    (∀ i : Int, 5 < i → seed s ps i = false) := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [seed,seed,if_pos (by unfold stop at *;omega),if_pos (by unfold stop at *;omega),
      fixed ps i hi,fixed ps (i-14) (by omega),periodic]
    exact ⟨rfl,rfl⟩
  intro i hi
  rw [seed,if_neg (by omega)]
  obtain ⟨u,v⟩ := s
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Switch.packet u v < 2^6 by cases u <;> cases v <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.PhaseReader.Memory.Route.Waves
