import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSwitch

/-!
Select the two binary operations and the complementary phase bit separately from the debit and lower-word input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def team (x : Row) (o : Int) (T n N r u U : Nat) (c : Bool)
    (a b : Tape) (f : Op) (w : Bool) (k m : Nat) (j v : Bool) : Bool → Row :=
  let Y := machine x o T n N r u U c a b (fun _ => id) 0
  let d := (↑(address x o T n):Int)
  let t := endAt (date N r+u) 0 U
  tune (Y j v) (origin N) d t f w k m

def Panel (Y : Bool → Bool → Bool → Row) (x : Row) (o : Int) (T n N r u U : Nat) (a b : Tape)
    (f : Op) (w : Bool) (k m : Nat) (g h : Op) :=
  let d := (↑(address x o T n) : Int)
  let s := date N r
  let t := endAt (s+u) 0 U
  let z := origin N - biasAt (origin N) d (limit t m)
  (∀j v,let q := j && v
        let e := f q w
        Dual (Y j v) z d t q e (g q e) (h q e) k m ∧
        (∀p,(∀i<n,rail (Y j v p) z s (address x o T i)=(if v then b else a) i) ∧
          rail (Y j v p) z s d=(bias x o T n N r u b ^^ j)) ∧
        (∀i,intercept z d t≤i → Y j v true i=Y j v false i)) ∧
    ∀v p i,i<intercept z d t → Y false v p i=Y true v p i

variable {x : Row} {o : Int} {T n N r u U k m : Nat} {a b : Tape} {g h : Op}

theorem paired (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (q : Landing x o T n U)
    (A : report x o T n N r u a=true) (B : report x o T n N r u b=false)
    (c : Bool) (f : Op) (w : Bool) (rte : Routes k 44 g h) (M : 6153≤m) :
    Panel (team x o T n N r u U c a b f w k m) x o T n N r u U a b f w k m g h := by
  let s := date N r+u
  let t := endAt s 0 U
  let F : Plan := fun _ => id
  let d := (↑(address x o T n):Int)
  let Y := machine x o T n N r u U c a b F 0
  let Z : Bool → Seeds := fun i j v => precharge (Y j v) (origin N) d t f w k (if i then m else m+3)
  have P (j v : Bool) : block (Y j v) (origin N) d t=home (j && v) := by
    have a := (normalized z l p A B c (pad F 0) (total s 0 U)) j v _ (Nat.le_refl _)
    rw [padded,Nat.min_zero] at a
    unfold Y machine executeAt t s
    simp only
    rw [blockKept _ _ _ _ _ _ (Nat.le_refl _)]
    exact a
  constructor
  · intro j v
    have h := switch (g:=g) (h:=h) (k:=k) (P j v) (fixed z l p q A B c F 0 j v) f w rte M
    refine ⟨h,?_,sameData (Y j v) (origin N) d t f w k m⟩
    intro i
    have e := preservedLoad z l p r U c a b F 0 (Z i) (fun j v =>
      (ignite (Y j v) (origin N) d t f w k (if i then m else m+3)).1)
    have G := placed (Z i j v) (origin N) d (limit t m) (date N r)
    exact ⟨fun j' h' => (congrFun G _).trans ((e j v).1 j' h'),(congrFun G _).trans (e j v).2⟩
  intro v b' i L
  let n' := if b' then m else m+3
  have p' := boundaryOf z l p r U c a b F 0 v
  have e := common z l p r U c a b F 0 v
  have z' := joinWest (covered p' (longPlan f w k n') (onset n'+44))
    (issueWest p' e _ _) (terminalRow (origin N) d (t+(onset n'+44)))
  exact z' (i+biasAt (origin N) d (limit t m)) (by unfold t s d;unfold intercept at *;omega)

theorem thirdControl (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u) (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w g h m,6153≤m →
        Panel (team x o T n N r (u+e) U c a b f w (Packed.script g h) m)
          x o T n N r (u+e) U a b f w (Packed.script g h) m g h := by
  obtain ⟨U,q⟩ := landing z n
  obtain ⟨e,t,y⟩ := selectable (n:=n) z N r u
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,A,B⟩ := y i j
  exact ⟨a,b,v,fun c f w g h _ M => paired (g:=g) (h:=h) (k:=Packed.script g h)
    z l (by omega) q A B c f w (Packed.choices g h) M⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
