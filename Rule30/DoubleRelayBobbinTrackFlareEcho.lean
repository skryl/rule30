import Rule30.CompassQueueFlarePort
import Rule30.CenterEdge

/-! A single row of seven sites can test the Flare clock without knowing
its phase. Every additional quiet tick forces one further site to the west
of the initial row to agree with that same clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false

/-- Increasing sites from -5 through 1, with -5 in the low bit. -/
def legal : List Nat := [110,35,52,23,112,24,45,36,62,3,68]
def alarm (x : Row) := word x (-5) 7 ∉ legal
def clear (x : Row) := word x (-5) 7 ∈ legal
def matchAt (x : Row) (p : Int) := ∀i : Int, -5≤i → i≤1 → x i=bit (p+i)

private def code (j : Nat) :=
  word (fun i => bit (12+13*↑j+i)) (-5) 7

private theorem words : ∀v : Fin 128,
    v.val ∈ legal ↔ v.val ∈ (List.range 11).map code := by decide +kernel

private theorem phase (p : Int) (h : p%13=12) :
    ∃j : Fin 11,p%143=12+13*(j.val:Int) := by
  exact ⟨⟨(p%143).toNat/13,by omega⟩,by dsimp;omega⟩

variable {x : Row} {p q : Int} {n : Nat}

theorem matched (h : matchAt x p) (l : p%13=12) : clear x := by
  obtain ⟨j,e⟩ := phase p l
  apply (words ⟨word x (-5) 7,Center.Reverse.short ..⟩).mpr
  apply List.mem_map.mpr
  refine ⟨j.val,List.mem_range.mpr j.isLt,?_⟩
  unfold code
  apply Center.words_equal
  intro i b
  rw [h _ (by omega) (by omega)]
  exact same (by omega)

theorem reading (h : clear x) : ∃p : Int,p%13=12 ∧ matchAt x p := by
  have m := (words ⟨word x (-5) 7,Center.Reverse.short ..⟩).mp h
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  refine ⟨12+13*↑j,by omega,?_⟩
  intro i l u
  have g := congrArg (fun z : Nat => z.testBit (i+5).toNat) e
  dsimp only [code] at g
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    show (-5:Int)+↑(i+5).toNat=i by omega] at g
  exact g.symm

/-- The interior five bits distinguish all eleven phases. -/
private theorem rigid (a : p%13=12) (b : q%13=12)
    (h : ∀i : Int,-4≤i → i≤0 → bit (p+i)=bit (q+i)) :
    p%143=q%143 := by
  have table : ∀j k : Fin 11,
      (∀v : Fin 5,bit (12+13*↑j.val+(-4+↑v.val))=bit (12+13*↑k.val+(-4+↑v.val))) →
      j=k := by decide +kernel
  obtain ⟨j,e⟩ := phase p a
  obtain ⟨k,f⟩ := phase q b
  have z : j=k := by
    apply table
    intro v
    rw [same (j:=p+(-4+↑v.val)) (by omega),same (i:=12+13*↑k.val+(-4+↑v.val))
      (j:=q+(-4+↑v.val)) (by omega)]
    exact h _ (by omega) (by omega)
  rw [e,f,z]

private theorem follows (h : matchAt x p) (l : p%13=12) (g : clear (Rule30.step x)) :
    matchAt (Rule30.step x) (p+39) := by
  obtain ⟨q,b,m⟩ := reading g
  have e := rigid (p:=p+39) (by omega) b (by
    intro i a u
    rw [←m _ (by omega) (by omega),Rule30.step,h _ (by omega) (by omega),
      h _ (by omega) (by omega),h _ (by omega) (by omega),
      show p+(i-1)=p+i-1 by omega,show p+(i+1)=p+i+1 by omega,tick]
    congr 1;omega)
  intro i a u
  rw [m _ a u]
  exact same (by omega)

/-- If a quiet interval has length n+1, the first row already agrees
with its phase on n extra cells. The proof only uses left permutivity
once the phase has been recovered. -/
theorem extendsWest (h : matchAt x p) (l : p%13=12)
    (g : ∀t≤n,clear (run x t)) : ∀i : Int, -5-↑n≤i → i≤1 → x i=bit (p+i) := by
  induction n generalizing x p with
  | zero =>
    intro i a b;exact h _ (by omega) b
  | succ n ih =>
    have d := ih h l (fun t m => g t (by omega))
    have v := follows h l (g 1 (by omega))
    have e := ih v (by omega) (by
      intro j a
      change clear (run (run x 1) j)
      rw [←run_add]
      exact g _ (by omega))
    intro i a b
    by_cases y : -5-↑n≤i
    · exact d _ y b
    have r := e (i+1) (by omega) (by omega)
    rw [Rule30.step,Int.add_sub_cancel,d (i+1) (by omega) (by omega),
      d (i+1+1) (by omega) (by omega),show p+39+(i+1)=p+(i+1)+39 by omega,←tick,
      show p+(i+1)-1=p+i by omega,show p+(i+1)+1=p+(i+1+1) by omega,
      localRule,localRule,Bool.xor_left_inj] at r
    exact r

/-- A 0011 at any shifted station excludes the corresponding clock. -/
theorem broken (e : lit x) : alarm x := by
  intro g
  obtain ⟨p,l,h⟩ := reading g
  have a : Base (fun i => bit (p+i)) 2 (p+2) :=
    fun i _ => by rw [show p+2+(i-2)=p+i by omega]
  apply a.quiet (by decide) (by omega)
  unfold lit at e ⊢
  rw [h _ (by decide) (by decide),h _ (by decide) (by decide),
    h _ (by decide) (by decide),h _ (by decide) (by decide)] at e
  exact e

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
