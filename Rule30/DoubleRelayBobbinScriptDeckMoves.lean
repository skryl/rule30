import Rule30.DoubleRelayBobbinScriptDeckStage

/-! A legal ordinary substitution or a prefix followed by a broadcast. Both repaired banks are literal output words. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {q : Q} {u v : Bank}

def rewrite (i : Instr Q) (u : Bank) := u.flatMap (change i)

theorem halt (p : Program Q) (q : Q) (u v : Bank)
    (eq : marks (select (p q)) u=marks (select (p q)) v) (h : mode (p q)=.halt) :
    Move (controller p) (load q u v) [] :=
  ⟨ready p q u v eq,by rw [Track.step,loadedKind,h]⟩

private theorem growBank (h : mode (p q)=.localStep) (u : Bank) :
    (u.map (Cell.plain q)).flatMap ((controller p).output false)=
      (rewrite (p q) u).map (.plain (dest q false (p q))) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    simp [controller,out,h,rewrite,List.flatMap_cons,List.map_append]

theorem ordinary (p : Program Q) (q : Q) (u v : Bank)
    (eq : marks (select (p q)) u=marks (select (p q)) v) (h : mode (p q)=.localStep) :
    Move (controller p) (load q u v)
      (load (dest q false (p q)) (rewrite (p q) u) (rewrite (p q) v)) := by
  refine ⟨ready p q u v eq,?_⟩
  rw [Track.step,loadedKind,h]
  change (load q u v).flatMap _=_
  rw [load,List.flatMap_append,List.flatMap_cons,growBank h,growBank h]
  simp [controller,out,h,load]

private theorem splitBank (h : mode (p q)=.prefix)
    (r : Bool) (u : Bank) (tail : List (Cell Q)) :
    sweep (controller p) r (u.map (Cell.plain q)++tail) =
      (scan (select (p q)) r u).map (.held q) ++
        sweep (controller p) (finishBit (select (p q)) r u) tail := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons,List.cons_append,sweep]
    rw [ih]
    simp [controller,out,flag,h,scan,finishBit]

theorem split (p : Program Q) (q : Q) (u v : Bank)
    (eq : marks (select (p q)) u=marks (select (p q)) v) (h : mode (p q)=.prefix) :
    let d := select (p q)
    let b := odd (marks d u)
    Move (controller p) (load q u v) (checked q (scan d false u) (scan d b v) b) := by
  dsimp only
  refine ⟨ready p q u v eq,?_⟩
  rw [Track.step,loadedKind,h]
  change sweep (controller p) false (load q u v)=_
  rw [load,splitBank h,sweep,parity,Bool.false_xor]
  rw [show (controller p).flag (.seam q)=false from rfl,Bool.xor_false,
    ←List.append_nil (v.map (Cell.plain q)),splitBank h]
  simp [controller,checked,out,h,sweep]

private theorem signals (p : Program Q) (q : Q) (u v : Bank) (b : Bool) :
    count (controller p) (checked q u v b)≤1 ∧ (checked q u v b).any (controller p).flag=b := by
  have base (w : Bank) :
      (w.map (Cell.held q)).filter (controller p).flag=[] ∧
      (w.map (Cell.held q)).any (controller p).flag=false := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons a w ih =>
      rw [List.map_cons,List.filter_cons,List.any_cons,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  rw [count,checked,List.filter_append,List.filter_cons,List.any_append,List.any_cons,
    (base u).1,(base v).1,(base u).2,(base v).2]
  cases b <;> exact ⟨by change _≤1; simp [controller,flag],rfl⟩

theorem primed (p : Program Q) (q : Q) (u v : Bank) (b : Bool) :
    Ready (controller p) (checked q u v b) := by
  rw [Ready,checkedKind]
  refine ⟨by simp [checked],?_,fun h => by contradiction,fun _ => (signals ..).1⟩
  intro x hx
  simp only [checked,List.mem_append,List.mem_map,List.mem_cons] at hx
  rcases hx with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩ <;> rfl

private theorem releaseBank (p : Program Q) (q : Q) (b : Bool) (u : Bank) :
    (u.map (Cell.held q)).flatMap ((controller p).output b)=
      (u.map (adjust (select (p q)) b)).map (.plain (dest q b (p q))) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,List.flatMap_cons,ih];rfl

theorem release (p : Program Q) (q : Q) (u v : Bank) (b : Bool) :
    Move (controller p) (checked q u v b)
      (load (dest q b (p q)) (u.map (adjust (select (p q)) b))
        (repair (select (p q)) b ++ v.map (adjust (select (p q)) b))) := by
  refine ⟨primed ..,?_⟩
  rw [Track.step,checkedKind]
  change (checked q u v b).flatMap ((controller p).output ((checked q u v b).any _))=_
  rw [(signals p q u v b).2,checked,List.flatMap_append,List.flatMap_cons,
    releaseBank,releaseBank]
  rw [load,List.map_append];rfl

end Rule30.DoubleRelay.Bobbin.Script.Deck
