import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseLow
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseHigh

/-!
Three rays store the literal command and target. Every complete
clock pulse adds the low bit of the higher count to the target
exactly when the command is low. The last partial period prepares
the release on two adjacent rays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

variable {q f : Bool}

def pins (d f : Bool) := 2*d.toNat+4*(!(f ^^ d)).toNat
def ready (d f : Bool) := 2*(!d).toNat+4*f.toNat
def stored (q d f : Bool) := f ^^ (!d && q)
def date (i : Nat) := 48*i+425

private theorem whole : ∀d f,∀j : Fin 3,
    fillTrace cycle48.reverse (pins d f).testBit j.val=
      (pins d (f ^^ !d)).testBit j.val := by
  simp only [Repeat.many_ok]
  decide +kernel

private theorem part : ∀d f,∀j : Fin 3,
    fillTrace (cycle48.take 41).reverse (pins d f).testBit j.val=
      (ready d f).testBit j.val := by
  simp only [Repeat.many_ok]
  decide +kernel

private theorem many (d f : Bool) (k : Nat) :
    ∀j<3,fillTrace (Twin.train cycle48.reverse [] k) (pins d f).testBit j=
      (pins d (stored (parity k) d f)).testBit j := by
  induction k with
  | zero =>
    intro j l
    cases d <;> cases f <;> rfl
  | succ k ih =>
    have y : (stored (parity k) d f ^^ !d)=stored (parity (k+1)) d f := by
      have v : parity (k+1)=(!parity k) := by
        unfold parity
        by_cases e : k%2=1
        · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
        rw [decide_eq_false e,decide_eq_true (by omega)];rfl
      rw [v]
      cases d <;> cases f <;> cases parity k <;> rfl
    intro j l
    rw [Twin.train,fill_append,fillLocalMany ih _ j l,←y]
    exact whole _ _ ⟨j,l⟩

theorem length (i : Nat) : (prefixAt i).length=date i := by
  rw [prefixAt,Crystal.film,List.length_append,List.length_reverse,train_len,
    show cycle48.reverse.length=48 by rfl,show (cycle48.take 41).length=41 by rfl,
    List.length_nil,date]
  omega

theorem arrive (h : watch x n i b) (w : Window x n 3 (pins d f).testBit) :
    Future (steps x (date i)) n (gap b) ∧
    Window (steps x (date i)) n 3 (ready d (stored (parity i) d f)).testBit := by
  rw [watch,←List.reverse_reverse (prefixAt i)] at h
  obtain ⟨p,g⟩ := Live.split h
  rw [List.length_reverse,length] at g
  rw [At,List.length_reverse,length] at p
  refine ⟨g,?_⟩
  have y : parity (i+8)=parity i := by unfold parity;rw [show (i+8)%2=i%2 by omega]
  intro j l
  change drop (steps x (date i)) n j=_
  rw [Repeat.before,show trace _ _ _=_ from p,
    fillLocalMany (x:=drop x n) (y:=(pins d f).testBit) w _ _ l,prefixAt,Crystal.film,
    List.reverse_append,List.reverse_reverse,fill_append,fillLocalMany (many d f (i+8)) _ j l,y]
  exact part _ _ ⟨j,l⟩

structure OpenAt (x : Tape) (n : Nat) (q b d f : Bool) : Prop where
  release : x n=b
  strobe : x (n+1)=false
  clear : x (n+2)=false
  select : x (n+3)=(!d)
  target : x (n+4)=stored q d f
  rise : push x (n+1)=true

theorem atGap (h : Future x (n+2) (gap b)) :
    x n=b ∧ x (n+1)=false ∧ push x (n+1)=true := by
  have t : ∃u,gap b=(if b then warm else cold)::hot::u := by
    cases b <;> exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := t
  rw [e,future_cons,future_cons,Growth.decode,Growth.decode] at h
  obtain ⟨low,hi,_⟩ := h
  have g : ∀r s b : Bool,Growth.triple r s=(if b then warm else cold) → r=b ∧ s=false :=
    by decide
  have l : ∀r s : Bool,Growth.triple r s=hot → s=true := by decide
  exact ⟨(g _ _ _ low).1,(g _ _ _ low).2,l _ _ hi⟩

theorem openAt (h : watch x (n+2) i b) (w : Window x (n+2) 3 (pins d f).testBit) :
    OpenAt (steps x (date i)) n (parity i) b d f := by
  obtain ⟨p,r⟩ := arrive h w
  obtain ⟨a,c,t⟩ := atGap p
  have g : ∀ d f : Bool,
      (ready d f).testBit 0=false ∧ (ready d f).testBit 1=(!d) ∧
      (ready d f).testBit 2=f := by decide
  exact ⟨a,c,(r 0 (by decide)).trans (g _ _).1,(r 1 (by decide)).trans (g _ _).2.1,
    (r 2 (by decide)).trans (g _ _).2.2,t⟩

end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
