import Rule30.TrackChimeSlateFace

/-! The four-site face replaces the moving reference bit. A flag
starts at tick n+2 in column n-5. The launching train is precisely
the output of the binary dividers in the initial prefix. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire)
open Sieve (lamp)
set_option Elab.async false
set_option maxHeartbeats 500000

def sample (x : Row) (n j : Nat) := face (run x (n+(j+2))) n

variable (p : CTS.Program) (w : Word)

theorem raw (n j : Nat) (g : (lamp p w n (origin p w+j)).active=true) :
    sample (Cone.row p w) n j=(lamp p w n (origin p w+j)).expired := by
  by_cases z : n=0
  · rw [z,sample,Nat.zero_add,Cone.row,background]
    exact (Sieve.noZero _ _ _).symm
  obtain ⟨k,a,e,v⟩ := Sieve.valuation n (by omega)
  have f := Short.odd (Sieve.field p w) k a v
  rw [Sieve.unit,Nat.one_mul,←e] at f
  have l := (Sieve.present (u:=origin p w+j) (Sieve.unit p w) e v).mp g
  have h := Sieve.expired (u:=origin p w+j) (Sieve.unit p w) e v
  let d := (Sieve.field p w).distance k
  have t : (Sieve.field p w).tap k=↑(Sieve.rim p w)-↑d := rfl
  change origin p w+j≤d at l
  have a0 : origin p w=Sieve.rim p w+7 := rfl
  by_cases u : origin p w+j=d
  · have e0 : (lamp p w n (origin p w+j)).expired=true := h.mpr u
    rw [e0]
    exact feedback (x:=Penta.Observer.row p w) (u:=j+2) f (by omega)
  have e0 : (lamp p w n (origin p w+j)).expired=false :=
    Bool.eq_false_iff.mpr (fun b => u (h.mp b))
  rw [e0]
  have r : Pulse.Signal (Cone.row p w) n (-5-↑(j+2:Nat)) false :=
    ⟨by rw [Bool.xor_false];exact f.2 _ (by omega),fun i v => f.2 _ (by omega)⟩
  exact feedback (x:=Penta.Observer.row p w) (u:=j+2) r (by omega)

def start (n : Nat) := decide (2^origin p w ∣ n)
def on (n : Nat) : Nat → Bool
  | 0 => start p w n
  | j+1 => on n j && !sample (Cone.row p w) n j

def out (n j : Nat) := on p w n j && sample (Cone.row p w) n j

theorem space : origin p w≤(Sieve.field p w).distance (origin p w) := by
  have f (j : Nat) : j≤(Sieve.field p w).distance j := by
    induction j with
    | zero => omega
    | succ j ih => exact Nat.lt_of_le_of_lt ih (Sieve.strict (Sieve.field p w) (Nat.lt_succ_self j))
  exact f _

theorem running (n j : Nat) :
    on p w n j=(start p w n && (lamp p w n (origin p w+j)).active) := by
  induction j with
  | zero =>
    rw [on,Nat.add_zero]
    cases e : start p w n with
    | false => rfl
    | true =>
      have f := (Sieve.launches (j:=origin p w) (n:=n) (Sieve.unit p w)).mpr (of_decide_eq_true e)
      have g := (Sieve.untouched _ _ _ _).mp f
      have h : (lamp p w n (origin p w)).active=true :=
        (Sieve.untouched _ _ _ _).mpr (fun r l => g r (Nat.lt_of_lt_of_le l (space p w)))
      rw [h];rfl
  | succ j ih =>
    rw [on,ih,←Nat.add_assoc]
    let y := lamp p w n (origin p w+j)
    have v : (lamp p w n (origin p w+j+1)).active=(y.active && !y.expired) := by
      change (y.active && !(y.sample ^^ y.guide))=(y.active && !y.expired)
      rw [Sieve.Flag.expired]
      cases y.active <;> simp
    rw [v]
    cases e : (lamp p w n (origin p w+j)).active with
    | false => simp [y,e]
    | true => simp [raw p w _ _ e,y,e]

theorem sensing (n j : Nat) :
    out p w n j=(start p w n && (lamp p w n (origin p w+j)).expired) := by
  rw [out,running]
  cases e : (lamp p w n (origin p w+j)).active with
  | false => simp [Sieve.Flag.expired,e]
  | true => simp [raw p w _ _ e]

end Rule30.TrackChime.Slate
