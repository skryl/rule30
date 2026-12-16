import Rule30.PentaPostLiteral

/-! Replace only the payload of a literal. Its station trace
can be specified freely while the payload is crossing. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
variable (c : CTS.Program) {n d D j : Nat} {q : Signal}

def filler (n : Nat) := seed c (List.replicate n false)

theorem writes (l : start c n ≤ d) (u : d<stop c n) (q : Signal) :
    seed c (extract c q n) (-↑d) = word q d := by
  let i := offset c n-(d+2)
  have g : i<n := by
    unfold start at l;rw [bounds] at u;unfold i offset;omega
  have f : i<(extract c q n).length := by simpa [extract] using g
  have e := contents c (extract c q n) f
  rw [word_at (clear c _)] at e
  simp only [extract,List.length_ofFn,List.getElem_ofFn,
    show offset c n-(i+2)=d by rw [bounds] at u;unfold i offset;omega] at e
  exact e

theorem realize (h : ∀i<start c n,word q i=filler c n (-↑i)) (u : d<stop c n) :
    trace (seed c (extract c q n)) d=q d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have f : seed c (extract c q n) (-↑d)=word q d := by
      by_cases e : d<start c n
      · rw [h _ e,filler]
        exact fixed c (by simp [extract]) (by simpa [extract] using e)
      exact writes c (by omega) u q
    rw [←word_at (clear c _),word,word,read,read,
      causal (q':=q) (fun i l => ih i l (by omega)),Bool.xor_left_inj] at f
    exact f

def splice (n : Nat) (mask : Signal → Signal) (q : Signal) : Signal :=
  fun d => if d<start c n then polarity q d 0 else mask q d

def command (n : Nat) (r : Signal) : Signal :=
  fun d => if d<start c n then filler c n (-↑d) else r d

def stream (n : Nat) (mask : Signal → Signal) (r : Signal) :=
  wire (splice c n mask) (command c n r)

def input (n : Nat) (mask : Signal → Signal) (r : Signal) :=
  extract c (stream c n mask r) n

theorem length (n : Nat) (mask : Signal → Signal) (r : Signal) :
    (input c n mask r).length=n := by simp [input,extract]

theorem controls {mask : Signal → Signal} (a : Prior mask) (r : Signal)
    (l : start c n≤d) (u : d<stop c n) :
    let z := trace (seed c (input c n mask r))
    (z d ^^ mask z d)=r d := by
  have t : Prior (splice c n mask) := by
    intro q q' i h
    rw [splice,splice,causal h,a h]
  let s := stream c n mask r
  have y (i : Nat) : (s i ^^ splice c n mask s i)=command c n r i :=
    prescribed t _ _
  have f (i : Nat) (h : i<start c n) : word s i=filler c n (-↑i) := by
    have e := y i
    rw [splice,if_pos h,command,if_pos h] at e
    exact e
  have e := y d
  rw [splice,if_neg (by omega),command,if_neg (by omega)] at e
  dsimp only [input]
  rw [realize c f u,a (q':=s) (fun _ l => realize c f (by omega))]
  exact e

theorem free (r : Signal) (n : Nat) :
    ∃w : List Bool,w.length=n ∧
      ∀d,start c n≤d → d<stop c n → trace (seed c w) d=r d := by
  let m : Signal → Signal := fun _ _ => false
  refine ⟨input c n m r,length ..,?_⟩
  intro d l u
  have y := controls (mask:=m) c (fun _ _ _ _ => rfl) r l u
  simpa [m] using y

end Rule30.Penta.Post.Literal
