import Rule30.TagRelayClock

/-! A common periodic western exterior, a blank east, and two literal
input pins. All edits below are comparisons to the ordinary orbit. -/
namespace Rule30.TagRelay

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open HiddenTile.Birch (Returns Exterior)

def fixed := seed feed false false
def pinA (w : List Bool) := w[0]?.getD false
def pinB (w : List Bool) := w[1]?.getD false

def install (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => fixed (-1-↑(a+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+59) =>
    seed feed (pinA w) (pinB w) (-↑a+↑i.val)

def Pins (e : Encoding) := ∀w v j,e.row w j≠e.row v j ↔
    (j=54 ∧ pinA w≠pinA v) ∨ (j=57 ∧ pinB w≠pinB v)

variable {a d : Nat} {x : Row} {b c : Bool}

theorem periodic : ∃a d,0<d ∧ Exterior fixed a d := by
  have h := (ready feed false false).launch
  have r : Returns (view fixed (-1)) 95 (period*6) := by
    intro j l
    rw [Fir.view_run,Fir.view_run,view,view,run_add]
    exact (h.returned 6 _ (by omega)).trans (by
      rw [Nat.zero_add,cyclic.same]
      exact (h.base _ (by omega)).symm)
  obtain ⟨a,d,l,_,e⟩ := r.exterior (by decide)
  refine ⟨a+1,d,l,fun k => ?_⟩
  have z := e k
  rwa [view,view,show (-1:Int)+(-1-↑(a+k+d))= -1-↑(a+1+k+d) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at z

private theorem read (l : 0<d) (e : Exterior fixed a d)
    (w : List Bool) (j : Int) (u : j<59) :
    (install a d l).row w j=seed feed (pinA w) (pinB w) j := by
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [e.read l,show (-1:Int)-↑(a+(-↑a-j-1).toNat)=j by omega,
      fixed,seed,seed,if_pos (by omega),if_pos (by omega)]
  rw [dif_pos (by omega),show -(↑a:Int)+↑(j- -↑a).toNat=j by omega]

private theorem supplied (l : 0<d) (e : Exterior fixed a d) (w : List Bool) :
    Inputs ((install a d l).row w) feed (pinA w) (pinB w) := by
  constructor
  · intro j b
    rw [read l e _ _ (by omega)]
    exact (ready _ _ _).low _ b
  intro i b
  rw [read l e _ _ (by omega)]
  exact (ready _ _ _).pins _ b

private theorem pins (l : 0<d) (e : Exterior fixed a d) : Pins (install a d l) := by
  intro w v j
  by_cases g : j=54
  · rw [g,(supplied l e w).gate.1,(supplied l e v).gate.1]
    simp
  by_cases h : j=57
  · rw [h,(supplied l e w).gate.2.1,(supplied l e v).gate.2.1]
    simp
  simp only [g,h,false_and,false_or,iff_false,ne_eq]
  intro z
  apply z
  by_cases r : j<59
  · rw [read l e _ _ r,read l e _ _ r,seed,seed]
    split
    · rfl
    have word : ∀a b : Bool,∀i : Fin 13,i.val≠8 → i.val≠11 →
        (payload a b).testBit i.val=(155:Nat).testBit i.val := by decide +kernel
    exact (word _ _ ⟨(j-46).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)).trans
      (word _ _ ⟨(j-46).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)).symm
  rw [Encoding.row,Encoding.row]
  simp only [install,List.length_ofFn]
  rw [if_neg (by omega),if_neg (by omega),dif_neg (by omega),dif_neg (by omega)]

theorem physical : ∃e : Encoding,Pins e ∧ ∀w,Inputs (e.row w) feed (pinA w) (pinB w) := by
  obtain ⟨a,d,l,s⟩ := periodic
  exact ⟨install a d l,pins l s,supplied l s⟩

theorem Inputs.compare (h : Inputs x feed b c) (t : Nat) :
    trace x true t sensor≠run x t sensor ↔ ∃n : Nat,t=209997+69537*n := by
  have v (q : Bool) : lost 95 q t ↔ q=true ∧ ∃n : Nat,t=209997+69537*n := by
    unfold lost mark period
    constructor
    · rintro ⟨a,k,l,e⟩
      exact ⟨a,k-3,by omega⟩
    rintro ⟨a,k,e⟩
    exact ⟨a,k+3,by omega,by omega⟩
  have z := h.column false t
  have y := h.column true t
  rw [v,Bool.xor_false] at z
  rw [v,Bool.xor_true] at y
  change run x t sensor≠_ ↔ _ at z
  cases e : debit b c
  · rw [e] at z y
    have r : run x t sensor=clock t := Decidable.byContradiction fun p =>
      Bool.noConfusion ((z.mp p).1)
    rw [r,y]
    simp
  rw [e] at z y
  have r : trace x true t sensor=clock t := Decidable.byContradiction fun p =>
    Bool.noConfusion ((y.mp p).1)
  rw [r,ne_comm,z]
  simp

/-- All dates refer to physical sites on one orbit. Both continuations
have the same loaded tape. The edited one changes only (4,53). -/
theorem experiment :
    ∃e : Encoding,Pins e ∧ ∀a b : Bool,
      let x := e.row [a,b]
      run x 4 53=debit a b ∧
      (∀i,trace x true 4 i≠run x 4 i ↔ i=53) ∧
      (∀t,trace x true t sensor≠run x t sensor ↔ ∃n : Nat,t=209997+69537*n) ∧
      ∀edit : Bool,
        let q := debit a b ^^ edit
        let r := trace x edit
        Track r 95 q ∧ r 69632 4=q ∧
        source q 2=[true]++(if r 69632 4 then [] else [false,true]) ∧
        (∀t,detector.fires (r t) ↔ stop 95 q t) ∧
        (∀t,heard r t ↔ stop 95 q t) ∧
        (q=false → ∀t,r (t+417222) sensor=r t sensor) ∧
        (q=true → detector.fires (r 209671) ∧ r 209997 sensor=false) := by
  obtain ⟨e,p,h⟩ := physical
  refine ⟨e,p,?_⟩
  intro a b
  let x := e.row [a,b]
  have g : Inputs x feed a b := h [a,b]
  refine ⟨g.socket.bit,single x 4,g.compare,?_⟩
  intro edit
  have u := g.track edit
  exact ⟨u,u.append.2.2.2.1,u.append.2.2.2.2.1,u.spatial,u.vertical (by decide),
    fun v => g.live v,fun v => ⟨(g.first v).2.1,(g.first v).2.2.2.2⟩⟩

end Rule30.TagRelay
