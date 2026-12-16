import Rule30.QueueDialCoastRay

/-! The first inequality is found without knowing its address. Its earlier sample, oriented by the fixed west, gives the live bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
variable (p : CTS.Program) (w : Word) (n : Nat)

theorem clear (k : Nat) (l : k<stops p w n) :
    before (current p w n) (entry p w n) (H p w n) k=
    after (current p w n) (entry p w n) (H p w n) k := by
  have := stop p w n
  exact ((changes p w n k).2 _ (by omega)).symm

theorem crossed :
    before (current p w n) (entry p w n) (H p w n) (stops p w n)≠
    after (current p w n) (entry p w n) (H p w n) (stops p w n) := by
  rw [before,after,stop]
  exact Ne.symm (changes p w n _).1

theorem aligned (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) :
    ∃u,age p w n+early (H p w n) k=2^(Gauge.rank p w n+1)*(5+b.toNat+2*u) := by
  have f : w≠[] := Gauge.prior p w n (by rw [y];simp) 0 (Nat.zero_le _)
  have z : 2≤Gauge.rank p w n := by have := Skate.ready p w f;unfold Gauge.rank;omega
  obtain ⟨d,e⟩ : ∃d,H p w n=4*d := by
    have g : 2^2∣(2:Nat)^(Gauge.rank p w n) := Nat.pow_dvd_pow 2 z
    exact g
  refine ⟨2*body v+d+2*k,?_⟩
  have a : Gauge.age p w n=H p w n*(6+2*b.toNat+8*body v) := by
    rw [Gauge.age,release,y,body,Gauge.front]
    congr 1;omega
  rw [age,a,doubles,early,Nat.mul_comm 8 (H p w n),Nat.mul_assoc (H p w n) 8 k,
    Nat.mul_comm 4 (H p w n),Nat.mul_comm 2 (H p w n),Nat.mul_assoc (H p w n) 2,
    ←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
  congr 1;omega

theorem raw (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) :
    (frame (current p w n) (early (H p w n) k) (key p w n)==rail (key p w n))=b := by
  let q := unitClock p w
  obtain ⟨u,e⟩ := aligned p w n b v y k
  have f := q.stride 0 (Gauge.rank p w n+1) (5+b.toNat+2*u)
  rw [Nat.zero_add,q.zero,show q.tap (Gauge.rank p w n+1)=key p w n from rfl] at f
  rw [current,←Ruler.add,Gauge.member,e,f,←Gauge.fixed p w _ (negative p w n)]
  change ((q.x (key p w n) ^^ decide ((5+b.toNat+2*u)%2=1)) == q.x (key p w n))=b
  cases b <;> cases q.x (key p w n) <;> simp <;> omega

theorem found (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    test (current p w n) (entry p w n) (H p w n) k c ↔ k=stops p w n ∧ c=b := by
  have f : w≠[] := Gauge.prior p w n (by rw [y];simp) 0 (Nat.zero_le _)
  have g : (before (current p w n) (entry p w n) (H p w n) (stops p w n)==
      rail (entry p w n-↑(stops p w n)))=b := by
    rw [before,stop,raw p w n b v y]
  constructor
  · rintro ⟨_,h,l,a⟩
    rcases Nat.lt_trichotomy k (stops p w n) with s|s|s
    · exact False.elim (l (clear p w n _ s))
    · rw [s,g] at a;exact ⟨s,a⟩
    exact False.elim (crossed p w n (h _ s))
  rintro ⟨rfl,rfl⟩
  exact ⟨fits p w n f,clear p w n,crossed p w n,g.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
