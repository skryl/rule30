import Rule30.LampStopBankSiftTape

/-!
A displayed output bit of a selected token controls the physical
separator. This is uniform in both the length of the prefix and
the length of the bank still ahead of it. The edited test affects
one site only and then runs the unmodified rule forever.
-/
namespace Rule30.LampStop.Bank.TwinGate
open TrackSpool.Duo (Action)
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2800000

def retained (x : Row) (n j : Nat) :=
  run x (Sift.tick (n+j)) (Sift.site (2*n) (n-(j+1)))
def change (x : Row) (n j : Nat) :=
  Sift.trial x (2*n) (n+j) (n-(j+1))

theorem sample (x : Row) (n i l m j : Nat) (e : j<m) :
    (stream x n i l m)[j]?=some (run x (Sift.tick (i+j)) (Sift.site n (l-(j+1)))) := by
  induction m generalizing i l j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [stream]
    | succ j =>
      rw [stream,List.getElem?_cons_succ,ih _ _ _ (by omega),
        show i+1+j=i+(j+1) by omega,show l-1-(j+1)=l-(j+1+1) by omega]

theorem nth (x : Row) (n m j : Nat) (e : j<m) :
    (tape x n m)[j]?=some (retained x n j) := sample x _ _ _ _ _ e

variable {Q : Type} (p : Program Q) (s : Two.Config Q) {u v : Twin.Bank} {x : Row}
  (l : Twin.Fit s u) (r : Twin.Fit s v) (h : Twin.mode (p s.pc)=.prefix)
  (west : ∀i<seam (Twin.load s.pc u v).length,x i=code (Twin.controller p) (Twin.load s.pc u v) i)
include l r h west

theorem cause (y z : Twin.Bank) (a : Twin.Token) (decomp : u=y++a::z)
    (active : Twin.hit (Twin.axis (p s.pc)) a=true) :
    let n := (Twin.load s.pc u v).length
    let b := pin x n u.length
    let j := y.length
    let alt := change x n j
    retained x n j=(!bit (Twin.axis (p s.pc)) y) ∧
    (∀i,alt (Sift.tick (n+j)) i≠run x (Sift.tick (n+j)) i ↔
      i=Sift.site (2*n) (n-(j+1))) ∧
    alt (tick (n+u.length)) (site (2*n) (n-u.length))=(!b) ∧
    (∀t,detector.fires (run x t) ↔ t=date (2*n) ∧ p (Twin.dest s.pc b (p s.pc))=.halt) ∧
    (∀t,detector.fires (alt t) ↔ t=date (2*n) ∧ p (Twin.dest s.pc (!b) (p s.pc))=.halt) := by
  let c := Twin.controller p
  let w := Twin.load s.pc u v
  let d := Twin.axis (p s.pc)
  let n := w.length
  let f := testHead c w
  let head := first c w++tokens d y
  let mid := tokens d z
  let back := right p s.pc v
  let pre := bit d y
  let b := bit d u
  have eq : left p s.pc u v=head++Sift.token true::mid := by
    have tok : action d a=Sift.token true := by
      unfold action;rw [show Twin.hit d a=true from active];rfl
    dsimp only [left,head,c,w,d,mid]
    rw [decomp,tokens,List.map_append,List.map_cons,tok]
    simp only [tokens,List.append_assoc]
  have all : head++Sift.token true::(mid++back)=both c w := by
    rw [split p h,eq];simp only [head,back,List.append_assoc,List.cons_append]
  have g : ∀i<cut (head++Sift.token true::(mid++back)).length,
      x i=board zero (head++Sift.token true::(mid++back)) f i := by
    rw [all,short];exact west
  have len : (head++Sift.token true::(mid++back)).length=2*n := by rw [all,short]
  have lh : head.length=n+y.length := by
    rw [show head=first c w++tokens d y from rfl,List.length_append,firstSize]
    simp [tokens,n]
  have lb : back.length=n-u.length := (lengths p s.pc u v).2
  have lm : mid.length=z.length := List.length_map _
  have lu : u.length=y.length+1+mid.length := by rw [decomp,lm,List.length_append,List.length_cons];omega
  have tail : (mid++back).length=n-(y.length+1) := by
    rw [List.length_append,lb]
    have enough : u.length≤n := by simp [n,w,Twin.load]
    omega
  have same := Twin.same l r d
  have e : scan zero head=⟨pre,false⟩ := by
    dsimp only [head,c,w]
    rw [join,requestStrip p same h,zero,through,Bool.false_xor]
  have preloaded : scan ⟨pre,false⟩ mid=⟨!b,false⟩ := by
    have z0 : scan zero (left p s.pc u v)=⟨b,false⟩ := before p same h
    rw [eq,join,e,scan] at z0
    change scan ⟨pre ^^ true,false⟩ (tokens d z)=_ at z0
    dsimp only [mid]
    rw [through] at z0 ⊢
    have y0 := congrArg TrackSpool.Quad.Q.lo z0
    change (pre ^^ true ^^ bit d z)=b at y0
    rw [←y0]
    cases pre <;> cases bit d z <;> rfl
  have final : scan ⟨pre,false⟩ (mid++back)=⟨true,!b⟩ := by
    have rb : bit d v=b := by rw [bit,←same];rfl
    rw [join,preloaded,show back=right p s.pc v from rfl,after,rb]
    cases b <;> rfl
  have pos := Sift.exposed zero head (mid++back) f e true g
  have down := Sift.downstream zero head mid f e back g
  have hit := Sift.fires zero head (mid++back) f e g
  dsimp only at pos down hit
  rw [len,lh,tail,Bool.true_and,Bool.xor_true] at pos
  rw [len,lh,tail,lb,preloaded,show n+y.length+1+mid.length=n+u.length by omega] at down
  simp only [len,lh,tail,final] at hit
  obtain ⟨pinEq,norm,_⟩ := result p s l r h west
  have actual : pin x n u.length=b := pinEq.trans (Twin.tested l d).symm
  refine ⟨pos,Sift.only _ _ _ _,?_,norm,?_⟩
  · rw [actual];exact down
  intro t
  rw [actual]
  exact (hit t).trans (and_congr_right fun _ => verdict p h u v _)

end Rule30.LampStop.Bank.TwinGate
