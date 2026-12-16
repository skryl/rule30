import Rule30.CompassBellApertureSevenSoundPortRivetFreeRangeTrace
import Rule30.Cascade

/-!
An eventually periodic pair of columns on an uninterrupted Rivet
clock has a period bounded below by its distance from the receiver.
This includes transients of arbitrary length. A fixed temporal
period cannot fill the eastern half-line of such a clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
open Plan.Packed (pack pack_bit pack_lt)

def Repeats (x : Row) (a s p : Nat) :=
  ∀u, view x (s+u) a=view x (s+p+u) a

variable {x : Row} {a b s p : Nat}

theorem Repeats.west (h : Repeats x b s p) (l : a≤b) : Repeats x a s p := by
  intro u
  have q := recover (l:=b-a+u) (x:=x) (y:=x) (s:=s) (t:=s+p)
    (i:=b) (j:=b) (fun j _ => h j) (b-a) u (by omega)
  rwa [show (b:Int)-↑(b-a:Nat)=↑a by omega] at q

theorem Repeats.fold (h : Repeats x a s p) (g : 0<p) (u : Nat) :
    view x (s+u) a=view x (s+u%p) a := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases v : u<p
    · rw [Nat.mod_eq_of_lt v]
    have q := h (u-p)
    rw [show s+p+(u-p)=s+u by omega] at q
    rw [←q,ih _ (by omega),Nat.mod_eq_sub_mod (by omega : p≤u)]

def recording (x : Row) (s p a : Nat) := Plan.Packed.pack (fun i =>
  if i<p then (view x (s+i) a).1 else (view x (s+(i-p)) a).2) (2*p)

theorem same (q : recording x s p a=recording x s p b) {u : Nat} (l : u<p) :
    view x (s+u) a=view x (s+u) b := by
  have r := congrArg (fun z : Nat => z.testBit u) q
  have t := congrArg (fun z : Nat => z.testBit (p+u)) q
  simp only [recording,Plan.Packed.pack_bit,decide_eq_true (by omega : u<2*p),Bool.true_and,if_pos l] at r
  simp only [recording,Plan.Packed.pack_bit,decide_eq_true (by omega : p+u<2*p),Bool.true_and,
    if_neg (by omega : ¬p+u<p),show p+u-p=u by omega] at t
  exact Prod.ext r t

theorem bound (h : Live x) (q : Repeats x b s p) (g : 0<p) : b<2^(2*p) := by
  apply Classical.byContradiction
  intro v
  obtain ⟨i,j,k,l,r⟩ := Cascade.duplicate (2^(2*p)) (recording x s p) (fun _ => Plan.Packed.pack_lt _ _)
  apply different h h k s s
  intro u _
  rw [(q.west (a:=i) (by omega)).fold g u,(q.west (a:=j) (by omega)).fold g u]
  exact same r (Nat.mod_lt u g)

theorem noPeriod (h : Live x) (p : Nat) (g : 0<p) (j : Nat) :
    ∃b≥j, ∀s, ¬Repeats x b s p := by
  refine ⟨j+2^(2*p),Nat.le_add_right _ _,fun s q => ?_⟩
  have := bound h q g
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet.Free.Range
