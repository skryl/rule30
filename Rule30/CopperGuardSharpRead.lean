import Rule30.CopperGuardSharpEast

/-! A finite test on a pair of stationary sites. Its delay is
one less than the greatest reconstructed western offset. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

abbrev Tape := Nat → Bool × Bool

def record (x : Row) (i : Int) (t : Nat) : Tape := fun u =>
  (run x (t+u) (i-1),run x (t+u) i)

def read (r : Tape) : Nat → Nat → Bool
  | 0,u => (r u).2
  | 1,u => (r u).1
  | j+2,u => read r (j+1) (u+1) ^^ (read r (j+1) u || read r j u)

def inspect (n : Nat) (r : Tape) :=
  decide (¬∀d : Fin (n+1), ¬(3≤d.val ∧ ∀j : Fin (n+5), d.val≤j.val+3 →
    read r j.val 0=expected (↑d.val-↑j.val)))

variable {x : Row} {t n j u : Nat} {i : Int} {r v : Tape}

theorem value (j u : Nat) :
    read (record x i t) j u=run x (t+u) (i-↑j) := by
  induction j using Nat.strongRecOn generalizing u with
  | ind j ih =>
    match j with
    | 0 => simp [read,record]
    | 1 => rfl
    | j+2 =>
      rw [read,ih _ (by omega),ih _ (by omega),ih _ (by omega),←Nat.add_assoc,
        run,step,localRule,show i-↑(j+1:Nat)-1=i-↑(j+2:Nat) by omega,
        show i-↑(j+1:Nat)+1=i-↑j by omega]
      simp

theorem uses (e : ∀k≤n,r k=v k) (a : u≤n) (b : j+u≤n+1) : read r j u=read v j u := by
  induction j using Nat.strongRecOn generalizing u with
  | ind j ih =>
    match j with
    | 0 => rw [read,read,e _ a]
    | 1 => rw [read,read,e _ a]
    | j+2 =>
      rw [read,read,ih _ (by omega) (by omega) (by omega),
        ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega)]

theorem latest (e : ∀k≤n+3,r k=v k) : inspect n r=inspect n v := by
  have p (j : Fin (n+5)) : read r j.val 0=read v j.val 0 :=
    uses e (by omega) (by omega)
  simp only [inspect,p]

end Rule30.Copper.GuardSharp
