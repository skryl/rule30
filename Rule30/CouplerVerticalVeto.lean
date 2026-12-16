import Rule30.CouplerVerticalGenerated

/-! A causal comparison with the same receiver history up to (and
including) activation. Vetoes below are diagnostic copies only. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Vertical
open Copper QueueVeto.Contact

/-- A record of observations on a separate copy. The bit at site −30
is unaffected at the instant of editing. -/
def diagnostic (x : Row) (T : Nat) (y : Row) (u : Nat) :=
  if u≤T then run x u (-30) else run y (u-T) (-30)

def observed (f : Nat → Bool) (u : Nat) :=
  115≤u ∧ ∀ j<116, f (u-115+j)=marker.testBit j

theorem genuine (x : Row) (u : Nat) :
    observed (fun t => run x t (-30)) u ↔ fires x u := Iff.rfl

variable {x y z : Row} {T : Nat}

private theorem block (a : Onset (fires x) (T+206)) (l : Lower z 0 4) (d : Off z 0)
    (w : ∀ i : Int, -268≤i → y i=z i) (e : run x T (-30)=y (-30))
    (u : Nat) (h : u≤T+238) : ¬observed (diagnostic x T y) u := by
  rintro ⟨k,f⟩
  by_cases r : u≤T
  · apply a.2 u (by omega)
    refine ⟨k,fun j p => ?_⟩
    have g := f j p
    rwa [diagnostic,if_pos (by omega)] at g
  have eq (v : Nat) (b : T≤v) (c : v≤u) :
      diagnostic x T y v=ground (4+(v-T)) 30 := by
    have g : diagnostic x T y v=run y (v-T) (-30) := by
      unfold diagnostic
      split
      · rw [show v=T by omega,Nat.sub_self,run];exact e
      rfl
    have q : run y (v-T) (-30)=run z (v-T) (-30) :=
      light_cone fun i b _ => w i (by omega)
    rw [g,q]
    exact Ancestry.wall l (t:=v-T) (fun j _ => by simpa using d 0 j) 30
  have i := f 114 (by decide)
  have j := f 115 (by decide)
  rw [eq _ (by omega) (by omega)] at i j
  let p := 4+(u-115+114-T)
  have e : ground p 30=true := i.trans (by decide +kernel)
  rw [show 4+(u-115+115-T)=p+1 by unfold p;omega] at j
  have z : ground (p+1) 30=true := j.trans (by decide +kernel)
  have v : ∀ a : Fin 13, ground a.val 30=true → ground (a.val+1) 30=false :=
    by decide +kernel
  have b := v ⟨p%13,by omega⟩
  simp only [ground,field,Nat.mod_mod,show (p%13+1)%13=(p+1)%13 by omega] at b
  exact Bool.false_ne_true ((b e).symm.trans z)

variable (q : Loop.Setup)

theorem loopVeto (u : Nat) (h : u≤Loop.date q+238) :
    let x := Loop.start q false
    ¬observed (diagnostic x (Loop.date q) (Loop.edited (run x (Loop.date q)))) u := by
  apply block (loopOn q) _ (Loop.suppress q.k) _ _ u h
  · intro i
    rw [Loop.edited,if_neg (by omega),Loop.floor]
  · intro i a
    rw [Loop.edited,Loop.edited,Loop.atRank _ _ _ a]
  rw [Loop.edited,if_neg (by decide)]

theorem equalVeto (u : Nat) (h : u≤Loop.span q+238) :
    let x := Equal.start q false
    ¬observed (diagnostic x (Equal.date q) (Equal.switched (Equal.readRow q false))) u := by
  let y := Equal.switched (Equal.readRow q false)
  have eq : diagnostic (Equal.start q false) (Equal.date q) y =
      diagnostic (Equal.start q false) (Loop.span q) (step y) := by
    funext t
    have r := Equal.full q
    by_cases e : t≤Equal.date q
    · rw [diagnostic,if_pos e,diagnostic,if_pos (by omega)]
    by_cases a : t=Loop.span q
    · subst t
      rw [diagnostic,if_neg e,diagnostic,if_pos (by omega),show Loop.span q-Equal.date q=1 by
          omega,run,run,Equal.vetoPlate _ _ (by omega),Equal.atRank _ _ (by omega),
          Loop.otherSites _ _ (by omega)]
    rw [diagnostic,if_neg e,diagnostic,if_neg (by omega),
      show t-Equal.date q=1+(t-Loop.span q) by omega,run_add]
    rfl
  dsimp only
  rw [eq]
  apply block (equalOn q) (Loop.floor q.k true) (Loop.quiet q.k) (Equal.vetoPlate q) _ u h
  rw [Equal.vetoPlate _ _ (by decide),Equal.atRank _ _ (by decide),
    Loop.otherSites _ _ (by decide)]

theorem generatedVeto (k u : Nat) (h : u≤QueueVeto.Generated.date k+238) :
    let x := QueueVeto.Generated.start k false
    let T := QueueVeto.Generated.date k
    ¬observed (diagnostic x T (QueueVeto.Generated.veto (run x T))) u := by
  have g := QueueVeto.Generated.panel k true
  have b := g.block (QueueVeto.Generated.polarity k true)
  apply block (Generated.positive k) g.1 b.1 _ _ u h
  · intro i a
    rw [QueueVeto.Generated.veto]
    split
    · subst i;exact (QueueVeto.Generated.polarity k true).symm
    rw [QueueVeto.Generated.atRank _ _ _ a,QueueVeto.Generated.samePlate _ _ (by assumption)]
  rw [QueueVeto.Generated.veto,if_neg (by decide)]

end Vertical
end Rule30.Coupler
