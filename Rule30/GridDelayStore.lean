import Rule30.GridDelayWord

/-!
Signed updates and a literal read. A positive update contributes
K + P and a negative one K − P, where K depends only on width
and P packs the prefix parities generated inside that update.
All commands travel on a single pulse.
-/
namespace Rule30.Grid.DelayWord
open ForwardLoom ForwardLoom.Weave

abbrev Edit := Bool × Word

def number (x : Word) := pack (digits false x)
def adjust (e : Edit) : Int := if e.1 then number e.2 else -↑(number e.2)
def widthOf (e : Edit) := limit e.2.length
def amount (es : List Edit) : Int := (es.map adjust).sum
def bias (es : List Edit) := (es.map widthOf).sum
def turns (es : List Edit) := (es.map fun e => e.2.length).sum

def change (e : Edit) := write e.1 1 e.2 ++ tests (!e.1) (widthOf e)
def modify (es : List Edit) : Script := es.flatMap change

theorem number_bound (x : Word) : number x≤limit x.length := by
  simpa only [digit_length,number] using bounded (digits false x)

theorem number_injective {x y : Word} (h : x.length=y.length) :
    number x=number y ↔ x=y := by
  refine ⟨fun e => ?_,congrArg number⟩
  have a := (unique (x:=digits false x) (y:=digits false y) (by simpa)).mp e
  simpa only [inverse] using congrArg (changes false) a

theorem changed (e : Edit) :
    value (change e) false=false ∧
    (score (change e) false:Int)=↑(widthOf e)+adjust e ∧
    trials (change e)=2*widthOf e ∧ Scale.flips (change e)=2*e.2.length := by
  obtain ⟨v,p,t,f⟩ := sample (!e.1) false (widthOf e)
  have a := geometry e.1 1 e.2
  simp only [change,value_add,restore,v,Balance.add,p,trials_add,a.1,t,flips_add,a.2,f,
    tally,adjust,Nat.one_mul,number]
  have h := number_bound e.2
  unfold number at h
  cases e.1 <;> simp [points,widthOf] <;> omega

theorem modified (es : List Edit) :
    value (modify es) false=false ∧
    (score (modify es) false:Int)=↑(bias es)+amount es ∧
    trials (modify es)=2*bias es ∧ Scale.flips (modify es)=2*turns es := by
  induction es with
  | nil => simp [modify,bias,amount,turns,value,score,trials,Scale.flips]
  | cons e es ih =>
    obtain ⟨v,p,t,f⟩ := changed e
    simp only [show modify (e::es)=change e++modify es from rfl,bias,amount,turns,
      List.map_cons,List.sum_cons,value_add,v,Balance.add,trials_add,t,flips_add,f] at *
    exact ⟨ih.1,by omega,by omega,by omega⟩

theorem cancel (es : List Edit) (x : Word) :
    amount ((true,x)::(false,x)::es)=amount es := by
  simp [amount,adjust,←Int.add_assoc]
  omega

/-- The guard consists of zero-score tests. Its length depends on
the width of the first word and the requested retention interval. -/
def guard (n g : Nat) := 5*limit n+19+g
def after (n g : Nat) (es : List Edit) (u : Word) :=
  tests true (guard n g) ++ modify es ++ ask 1 u

def script (x : Word) (g : Nat) (es : List Edit) (u : Word) :=
  write true 1 x ++ after x.length g es u

def bound (es : List Edit) (u : Word) := bias es+limit u.length

def install (x : Word) (g : Nat) (es : List Edit) (u : Word) : Row :=
  Balance.board (fun _ => false) (script x g es u) (bound es u)

theorem specification (x : Word) (g : Nat) (es : List Edit) (u : Word) :
    (score (script x g es u) false:Int) - ↑(bound es u) =
      ↑(number x)+amount es-↑(pack u) := by
  have a := (sample true false (guard x.length g))
  have m := modified es
  have r := (request 1 u).1
  simp only [script,after,bound,Balance.add,value_add,restore,tally,if_true,Nat.one_mul,
    a.1,a.2.1,m.1,number,show points (some true) false=0 from rfl,Nat.mul_zero] at *
  omega

theorem shape (x : Word) (g : Nat) (es : List Edit) (u : Word) :
    trials (script x g es u)=limit x.length+guard x.length g+2*bias es+limit u.length ∧
    Scale.flips (script x g es u)=2*x.length+2*turns es := by
  have a := (sample true false (guard x.length g)).2.2
  have m := (modified es).2.2
  have r := (request 1 u).2
  have h := geometry true 1 x
  simp only [script,after,trials_add,flips_add,h.1,h.2,a.1,a.2,m.1,m.2,r.1,r.2,Nat.one_mul]
  exact ⟨by omega,by omega⟩

/-- The detector is the same at every width, date, update and query. -/
theorem alarm (x : Word) (g : Nat) (es : List Edit) (u : Word) :
    Scale.detector.eventually (install x g es u) ↔
      (number x:Int)+amount es≠↑(pack u) := by
  have h := specification x g es u
  rw [install,Balance.result]
  omega

theorem readout (x u : Word) (g : Nat) (h : x.length=u.length) :
    Scale.detector.eventually (install x g [] u) ↔ digits false x≠u := by
  rw [alarm,show amount []=0 from rfl,Int.add_zero,Ne,Int.ofNat_inj,number,
    unique (by simpa)]

theorem separates {x y : Word} (g : Nat) (h : x.length=y.length) (d : x≠y) :
    ∃ u, u.length=x.length ∧ ¬Scale.detector.eventually (install x g [] u) ∧
      Scale.detector.eventually (install y g [] u) := by
  refine ⟨digits false x,digit_length ..,?_,?_⟩
  · rw [readout _ _ _ (by simp)]
    exact fun n => n rfl
  rw [alarm,show amount []=0 from rfl,Int.add_zero,Ne,Int.ofNat_inj]
  exact fun e => d ((number_injective h).mp e.symm)

end Rule30.Grid.DelayWord
