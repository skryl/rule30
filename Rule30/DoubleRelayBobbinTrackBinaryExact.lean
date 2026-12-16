import Rule30.DoubleRelayBobbinTrackBinaryCost

/-! The longest demand for a binary pointer controller is attained by
a first start cell holding both pointers. Its two check cells have one
broadcast flag between them. This computes the payload length without
enumerating the slots, even for a large fixed interpreter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Binary
open Weave.Counter (Program)
open Weave.Counter.Small (symbols Letter)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {α : Type} (a : Alphabet α) (c : Controller α) (l : Lane)
  (d : Bool) (x : α)

private theorem empty_cost (h : c.output (signal c l x) x=[]) :
    a.demand c (l,.cell d x)=32*a.B+2 := by
  simp only [Alphabet.demand,Alphabet.left,Alphabet.right,parts,h,Alphabet.tape,
    List.flatMap_singleton,Alphabet.block_length,width,List.length_cons,List.length_nil]
  omega

private theorem one_cost {y : α} (h : c.output (signal c l x) x=[y]) :
    a.demand c (l,.cell d x)=16*a.B+width c a.B (.cell d y)+2 := by
  simp only [Alphabet.demand,Alphabet.left,Alphabet.right,parts,h,mark,List.map_nil,
    Alphabet.tape,List.flatMap_singleton,Alphabet.block_length,width,List.length_cons,List.length_nil]
  omega

private theorem two_cost {y z : α} (h : c.output (signal c l x) x=[y,z]) :
    a.demand c (l,.cell d x)=16*a.B+width c a.B (.cell d y)+
      width c a.B (.cell false z)+3 := by
  simp only [Alphabet.demand,Alphabet.left,Alphabet.right,parts,h,mark,List.map_cons,List.map_nil,
    Alphabet.tape,List.flatMap_cons,List.flatMap_nil,List.length_append,
    Alphabet.block_length,width,List.length_cons,List.length_nil]
  omega

private theorem fold_le {b : Nat} (r : 1≤b) {w : List Nat} (h : ∀x∈w,x≤b) :
    w.foldr max 1≤b := by
  induction w with
  | nil => exact r
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le]
    exact ⟨h _ (.head _),ih (fun _ e => h _ (.tail _ e))⟩

variable {n : Nat} (p : Program (Fin n))

private theorem twice {x y z : Letter (Fin n)} {b : Bool}
    (h : (Weave.Counter.Small.machine p).output b x=[y,z]) :
    Weave.Counter.stopping p x.pc=false ∧
    (Weave.Counter.Small.machine p).kind y=.broadcast ∧ (Weave.Counter.Small.machine p).kind z=.broadcast ∧
    (Weave.Counter.Small.machine p).flag z=false := by
  have e := Weave.Counter.Small.lift p b x
  rw [h,List.map_cons,List.map_cons,List.map_nil] at e
  cases t : (Weave.Counter.Small.expand x).phase <;>
    cases f : Weave.Counter.stopping p (Weave.Counter.Small.expand x).pc <;>
    simp [Weave.Counter.controller,Weave.Counter.output,t,f,Weave.Counter.double] at e
  have g : Weave.Counter.stopping p x.pc=false := f
  simp only [Weave.Counter.Small.machine,e.1,e.2,Weave.Counter.kind,Weave.Counter.flag,g]
  exact ⟨trivial,trivial,trivial,rfl⟩

private theorem upper (v : Nat) (h : 36*(symbols n).B+2≤v)
    (hi : ∀q, Weave.Counter.stopping p q=false → 50*(symbols n).B+3≤v) :
    (symbols n).capacity (Weave.Counter.Small.machine p) ≤ v := by
  apply fold_le (by omega)
  intro k j
  obtain ⟨⟨l,s⟩,_,rfl⟩ := List.mem_map.mp j
  cases s with
  | cell d x =>
    cases e : (Weave.Counter.Small.machine p).output (signal (Weave.Counter.Small.machine p) l x) x with
    | nil => rw [empty_cost _ _ _ _ _ e]; omega
    | cons y ys =>
      cases ys with
      | nil =>
        rw [one_cost _ _ _ _ _ e]
        have := width_hi (Weave.Counter.Small.machine p) (symbols n).B (.cell d y)
        omega
      | cons z zs =>
        have r := Weave.Counter.Small.two p x (signal (Weave.Counter.Small.machine p) l x)
        rw [e,List.length_cons,List.length_cons] at r
        have u : zs=[] := List.length_eq_zero_iff.mp (by omega)
        subst zs
        obtain ⟨act,f,g,w⟩ := twice p e
        have := hi _ act
        rw [two_cost _ _ _ _ _ e,width,width,f,g,w]
        cases (Weave.Counter.Small.machine p).flag y
        · change 16*(symbols n).B+(16*(symbols n).B+0)+(16*(symbols n).B+0)+3≤v
          omega
        · change 16*(symbols n).B+(16*(symbols n).B+2*(symbols n).B)+(16*(symbols n).B+0)+3≤v
          omega
  | _ =>
    simp only [Alphabet.demand,Alphabet.left,Alphabet.right,parts,Alphabet.tape,
      List.flatMap_singleton,Alphabet.block_length,width,List.length_cons,List.length_nil]
    omega

private theorem slot (x : Letter (Fin n)) :
    (symbols n).demand (Weave.Counter.Small.machine p) (.even,.cell true x) ≤
      (symbols n).capacity (Weave.Counter.Small.machine p) := by
  have ok' : ok (Weave.Counter.Small.machine p) .even (.cell true x)=true := by
    rw [ok];split <;> rfl
  exact Alphabet.fold_high (List.mem_map.mpr
    ⟨(.even,.cell true x),((symbols n).mem_slots _ _ _).mpr ok',rfl⟩)

theorem capacity_exact (q : Fin n) (h : Weave.Counter.stopping p q=false) :
    (symbols n).capacity (Weave.Counter.Small.machine p)=50*(symbols n).B+3 := by
  apply Nat.le_antisymm (upper p _ (by omega) (by intros;omega))
  let x : Letter (Fin n) := ⟨q,true,true,1,0⟩
  let y : Letter (Fin n) := ⟨q,true,true,1,1⟩
  let z : Letter (Fin n) := ⟨q,false,false,0,1⟩
  have e : (Weave.Counter.Small.machine p).output (signal (Weave.Counter.Small.machine p) .even x) x=[y,z] := by
    change (if Weave.Counter.stopping p q then [] else
      Weave.Counter.double (Weave.Counter.Small.expand x)).map Weave.Counter.Small.shrink=_
    rw [h]
    rfl
  obtain ⟨_,f,g,w⟩ := twice p e
  have j : (Weave.Counter.Small.machine p).flag y=true := by
    change (true && (if (Weave.Counter.order p q).useX then true else true))=true
    simp
  have r := slot p x
  rw [two_cost _ _ _ _ _ e,width,width,f,g,w,j] at r
  change 16*(symbols n).B+(16*(symbols n).B+2*(symbols n).B)+(16*(symbols n).B+0)+3≤_ at r
  omega

theorem capacity_idle (q : Fin n) (h : ∀q, Weave.Counter.stopping p q=true) :
    (symbols n).capacity (Weave.Counter.Small.machine p)=36*(symbols n).B+2 := by
  apply Nat.le_antisymm (upper p _ (by omega) (fun i e => by rw [h i] at e;contradiction))
  let x : Letter (Fin n) := ⟨q,false,false,0,1⟩
  let y : Letter (Fin n) := ⟨q,false,false,0,5⟩
  have e : (Weave.Counter.Small.machine p).output (signal (Weave.Counter.Small.machine p) .even x) x=[y] := by
    change [Weave.Counter.Small.shrink (if (Weave.Counter.order p q).down && false then _
      else {Weave.Counter.Small.expand x with phase := .split})]=_
    simp only [Bool.and_false,Bool.false_eq_true,↓reduceIte]
    rfl
  have f : (Weave.Counter.Small.machine p).kind y=.prefix := rfl
  have g : (Weave.Counter.Small.machine p).flag y=true := by
    have a : (Weave.Counter.Small.item 5).a=true := by decide +kernel
    simp only [Weave.Counter.Small.machine,Weave.Counter.flag,
      show (Weave.Counter.Small.expand y).phase=.split from rfl]
    simp only [Weave.Counter.Small.expand,y,a]
  have r := slot p x
  rw [one_cost _ _ _ _ _ e,width,f,g] at r
  change 16*(symbols n).B+(16*(symbols n).B+4*(symbols n).B)+2≤_ at r
  omega

theorem payload_exact (q : Fin n) (h : Weave.Counter.stopping p q=false) :
    (payload p).length=16*(symbols n).B*(50*(symbols n).B+3) := by
  rw [payload,Alphabet.program_length,Alphabet.size,capacity_exact p q h]


private theorem local_width (w : List α) (h : ∀x∈w,c.kind x=.localStep) :
    ((mark d w).map (width c a.B)).sum=w.length*(16*a.B) := by
  induction w generalizing d with
  | nil => simp [mark]
  | cons y ys ih =>
    have r := ih false (fun x m => h x (.tail _ m))
    rw [show mark d (y::ys)=.cell d y :: mark false ys by cases ys <;> rfl,
      List.map_cons,List.sum_cons,r,width,h y (.head _),List.length_cons,Nat.succ_mul ys.length]
    change 16*a.B+0+ys.length*(16*a.B)=ys.length*(16*a.B)+16*a.B
    omega

theorem input_exact (s : Two.Config (Fin n)) (h : ¬Two.stopped p s) :
    (input p s).length=8*((Weave.Counter.width (Weave.Counter.level s)+1)*(payload p).length+
      (Weave.Counter.width (Weave.Counter.level s)*(16*(symbols n).B)+18*(symbols n).B)) := by
  let w := Weave.Counter.Small.input s
  have len : w.length=Weave.Counter.width (Weave.Counter.level s) := by
    rw [show w=Weave.Counter.Small.input s from rfl,Weave.Counter.Small.input,List.length_map,
      Weave.Counter.compact,Weave.Counter.length]
  have mode (v : Letter (Fin n)) (m : v∈w) : (Weave.Counter.Small.machine p).kind v=.localStep := by
    have z := Weave.Counter.Small.start s
    have r := List.mem_map_of_mem (f:=Weave.Counter.Small.expand) m
    rw [show w=Weave.Counter.Small.input s from rfl,z,Weave.Counter.compact,Weave.Counter.encode,
      Weave.Counter.pack,Weave.Index.array] at r
    obtain ⟨j,_,e⟩ := List.mem_map.mp r
    change Weave.Counter.kind p (Weave.Counter.Small.expand v)=_
    rw [←e]
    change (if Weave.Counter.stopping p s.pc then Kind.halt else Kind.localStep)=_
    rw [if_neg (fun a => h ((Weave.Counter.halting p s).mp a))]
  have add (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  rw [input,Weave.length,word,Alphabet.input_length,List.map_append,add,
    local_width _ _ true w mode,len,payload,Alphabet.program_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,width]

end Rule30.DoubleRelay.Bobbin.Track.Binary
