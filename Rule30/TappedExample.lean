import Rule30.TappedPositions

/-!
A single-cell comparison at the live output. The same finite seed
supplies the two runs on regular rounds of the very same program.
-/
namespace Rule30.Ruler.Tapped.Flow.Demo
open Six.Route.Wide

def seen (j a : Nat) :=
  (a.testBit (indexAt (2*j)),a.testBit (indexAt (2*j+1)),a.testBit (indexAt (2*j+2)))

theorem contact {k i a : Nat} (band : Band (phase k) a) (le : i≤12) :
    raw k i=a.testBit (indexAt i) := by
  have lt : ∀ i : Fin 13, indexAt i.val<60 := by decide
  rw [raw,input,position i le,band.body _ (lt ⟨i,by omega⟩)]

theorem measure {j k n w l a : Nat} (band : Band (phase l) a)
    (range : 2*j+2<w) (width : w≤13) (eq : (k+4^j*n)%2^w=l%2^w) :
    observe (phase k) j n=seen j a := by
  have e := (literal.prefix_mod _ _ _).mpr eq
  unfold observe
  rw [phase_step]
  rw [show address (j+1)=ruler.fromSite (2*j+2) by rw [address,Nat.mul_succ]]
  change (raw (k+4^j*n) (2*j),raw (k+4^j*n) (2*j+1),raw (k+4^j*n) (2*j+2))=_
  rw [e _ (by omega),e _ (by omega),e _ (by omega),
      contact band (by omega : 2*j≤12),contact band (by omega : 2*j+1≤12),
      contact band (by omega : 2*j+2≤12)]
  rfl

theorem low (k j : Nat) (le : j≤1) :
    inspect (phase k) j=decision (fun n => seen j (short ((k+4^j*n)%32))) := by
  apply causal
  intro n _
  exact measure (w:=5) (short_at _ (by omega)) (by omega) (by decide)
    (by rw [show 2^5=32 by decide,Nat.mod_mod])

theorem mid (k j : Nat) (le : 2≤j) (lt : j≤3) (c : k%8=7) :
    inspect (phase k) j=decision (fun n => seen j (middle ((k+4^j*n)/8%64))) := by
  apply causal
  intro n _
  apply measure (w:=9) (middle_at _ (by omega)) (by omega) (by decide)
  rw [show 2^9=512 by decide]
  rcases (show j=2 ∨ j=3 by omega) with rfl|rfl
  · simp only [Nat.reducePow];omega
  simp only [Nat.reducePow];omega

theorem high (k j : Nat) (le : 4≤j) (lt : j≤5) (c : k%128=71) :
    inspect (phase k) j=decision (fun n => seen j (shift ((k+4^j*n)/128%64))) := by
  apply causal
  intro n _
  apply measure (w:=13) (shift_at _ (by omega)) (by omega) (by decide)
  rw [show 2^13=8192 by decide]
  rcases (show j=4 ∨ j=5 by omega) with rfl|rfl
  · simp only [Nat.reducePow];omega
  simp only [Nat.reducePow];omega

set_option maxRecDepth 1024
set_option maxHeartbeats 3000000

theorem entry :
    inspect (phase 36) 0=⟨true,false,3,true⟩ ∧
    inspect (phase 59) 1=⟨true,true,5,false⟩ ∧
    inspect (phase 151) 2=⟨false,true,1,false⟩ ∧
    inspect (phase 519) 3=⟨false,true,1,true⟩ := by
  rw [low 36 0 (by decide),low 59 1 (by decide),
    mid 151 2 (by decide) (by decide) (by decide),
    mid 519 3 (by decide) (by decide) (by decide)]
  decide +kernel

theorem on : OnTime (phase 36) 4 := by
  intro j lt
  unfold fixed
  have a : frame (phase 36) (tick 0)=phase 36 := origin _
  have b : frame (phase 36) (tick 1)=phase 59 := by simp only [phase,←add,tick,freq]
  have c : frame (phase 36) (tick 2)=phase 151 := by simp only [phase,←add,tick,freq]
  have d : frame (phase 36) (tick 3)=phase 519 := by simp only [phase,←add,tick,freq]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · rw [a,entry.1];rfl
  · rw [b,entry.2.1];rfl
  · rw [c,entry.2.2.1];rfl
  rw [d,entry.2.2.2];rfl

def rowAt (m : Nat) := round (phase 36) 4 m
def branch4 (b : Bool) : Decision := ⟨b,true,5,true⟩
def branch5 (b : Bool) : Decision := if b then ⟨false,true,5,false⟩ else ⟨true,true,3,false⟩

theorem state4 (m : Nat) : state (rowAt m) 4=phase (1991+8960*m) := by
  have e : arrival (rowAt m) 4=tick 4 := (replay on (35*m)).2.1
  rw [state,e,rowAt,round,phase_step,phase,phase,← add]
  simp only [tick,freq]
  apply congrArg (frame seed)
  omega

theorem issue4 (m : Nat) (b : Bool)
    (h : m%32=if b then 30 else 11) : issue (rowAt m) 4=branch4 b := by
  rw [issue,state4,high _ 4 (by decide) (by decide) (by omega)]
  have basic : ∀ z : Bool,
      decision (fun n => seen 4 (shift ((1991+8960*(if z then 30 else 11)+4^4*n)/128%64)))=
        branch4 z := by decide +kernel
  rw [←basic b]
  apply causal
  intro n _
  rw [←h]
  have e : (1991+8960*m+4^4*n)/128%64=(1991+8960*(m%32)+4^4*n)/128%64 := by
    rw [show 4^4=256 by decide];omega
  rw [e]

theorem ready4 (m : Nat) (b : Bool) (h : m%32=if b then 30 else 11) :
    ready (rowAt m) 4=phase (6599+8960*m) := by
  rw [ready,state4,issue4 _ _ h,freq,phase,phase,←add]
  change frame seed (384*(1991+8960*m)+384*4^4*18)=_
  apply congrArg (frame seed)
  omega

theorem state5 (m : Nat) (b : Bool) (h : m%32=if b then 30 else 11) :
    state (rowAt m) 5=phase (7879+8960*m) := by
  rw [show 5=4+1 by decide,state_step,duration]
  change frame _ (period 4*(issue _ 4).cost)=_
  rw [issue4 _ _ h,state4,freq,phase,phase,←add]
  change frame seed (384*(1991+8960*m)+384*4^4*23)=_
  apply congrArg (frame seed)
  omega

theorem issue5 (m : Nat) (b : Bool)
    (h : m%32=if b then 30 else 11) : issue (rowAt m) 5=branch5 b := by
  rw [issue,state5 _ _ h,high _ 5 (by decide) (by decide) (by omega)]
  have basic : ∀ z : Bool,
      decision (fun n => seen 5 (shift ((7879+8960*(if z then 30 else 11)+4^5*n)/128%64)))=
        branch5 z := by decide +kernel
  rw [←basic b]
  apply causal
  intro n _
  rw [←h]
  have e : (7879+8960*m+4^5*n)/128%64=(7879+8960*(m%32)+4^5*n)/128%64 := by
    rw [show 4^5=1024 by decide];omega
  rw [e]

end Rule30.Ruler.Tapped.Flow.Demo
