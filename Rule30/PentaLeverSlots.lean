import Rule30.PentaLeverRead

/-! Both settings agree on literal inputs, writes, validity and returns.
Only an enabled return has the first clock discrepancy at its seam. -/
namespace Rule30.Penta.Slant.Lever
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (launch position crossing)
open HiddenTile.Balance.Lever (panel)
set_option Elab.async false

def landing (n : Nat) := 34*n+1
def slots (l r : Word) := 2+(l.length+r.length)
def payload (l r : Word) := lead (slots l r)++(l++r.map (!·))
def machine (a : Bool) (l r : Word) := panel a (r.length-1) (payload l r)

structure Visit (a : Bool) (z : Row) (w : Word) (j : Int) (i n : Nat)
    (x b : Bool) (t : Nat) : Prop where
  order : 1<command x i ∧ command x i<written x i ∧ written x i<34*(i+1) ∧
    34*(i+1)<landing n ∧ landing n<t
  signal : ∀s,broken z (j+8280) s ↔ a=false ∧ s=t
  input : Slant.heads z j x i=Slant.frame x b
  issue : emitted z j x (written x i)=report x b
  back : emitted z j x t=report x b
  valid : label z j x (written x i)=b ∧ label z j x t=b
  packed : read (run z t) (j+↑t) (outAt x)=Slant.triple x b
  actual : SourceAt w i (Slant.heads z j x i) (emitted z j x t)

theorem visit (a : Bool) (k : Nat) (u : Word) (x b : Bool) (v : Word)
    (w : Word) (i n : Nat) (l : i<n) (d : (lead n).length≤u.length)
    (e : SourceAt w i (Slant.frame x b) (report x b)) :
    Visit a (panel a k (u++polarity x b::v)) w (laneAt k u v) i n x b (release u) := by
  let z := panel a k (u++polarity x b::v)
  let j := laneAt k u v
  have g := separate x i n l u d
  have ge : landing n<release u := by
    rw [lead,List.length_replicate] at d
    unfold release landing crossing;omega
  have p (t : Nat) (c : t≤release u) (s : List Nat) (h : ∀q∈s,q<8226) :
      read (run z t) (j+↑t) s=
        read (run (slot k u (polarity x b) v) t) (j+↑t) s := by
    apply List.map_congr_left
    intro q f
    have lt : t<crossing u+48 := by unfold release at c;omega
    exact (sample _ _ _ _ _ _ lt q (h q f)).trans
      (Slant.sample _ _ _ _ _ lt q (h q f)).symm
  have raw : Slant.heads z j x i=Slant.frame x b := by
    rw [Slant.heads,p _ (by omega) _ (by cases x <;> simp [rawAt] <;> omega)]
    exact (originals k u x b v (command x i) (by unfold release at g;omega) (initialPhase _ _)).1
  have packed (t : Nat) (c : t≤release u) (s : t%17=issue x) :
      read (run z t) (j+↑t) (outAt x)=Slant.triple x b ∧
        label z j x t=b ∧ emitted z j x t=report x b := by
    obtain ⟨o,r,_,_⟩ := issued k u x b v t (by unfold release at c;omega) s
    have m := p t c (outAt x) (by cases x <;> simp [outAt,offset] <;> omega)
    have y := p t c [tag x] (by cases x <;> simp [tag])
    simp only [read,List.map_cons,List.map_nil,List.cons.injEq,and_true] at y
    have e1 := m.trans o
    have e2 := y.trans r
    refine ⟨e1,e2,?_⟩
    rw [emitted,visible,e1,e2];rfl
  obtain ⟨h1,h2⟩ := laterPhase x i u
  obtain ⟨_,l1,d1⟩ := packed _ (by omega) h1
  obtain ⟨o,l2,d2⟩ := packed _ (by omega) h2
  refine ⟨⟨by cases x <;> simp [command,startPhase] <;> omega,g.1,g.2.1,by unfold landing;omega,ge⟩,
    ?_,raw,d1,d2,⟨l1,l2⟩,o,?_⟩
  · intro s
    have q := trigger a k u (polarity x b::v) s
    rwa [List.length_append,List.length_cons,show
      position k (u.length+(v.length+1)) u.length=laneAt k u v+8280 by
      unfold laneAt position
      rw [show u.length+1+v.length=u.length+(v.length+1) by omega];omega] at q
  erw [raw,d2]
  exact e

theorem west (a : Bool) (p : Word) (b : Bool) (s r : Word) :
    let l := p++b::s
    let n := slots l r
    let u := lead n++p
    Visit a (machine a l r) (startWord a l r) (laneAt (r.length-1) u (s++r.map (!·)))
      (2+p.length) n false b (release u) := by
  dsimp only
  have f := syntaxAt false b (2+p.length) (startWord a (p++b::s) r)
    (control a++field false p) (field false s++field true r) (by
      rw [List.length_append,show (control a).length=8 by rfl,width];omega) (by
      rw [startWord,input,fieldJoin];simp only [List.append_assoc])
  rw [machine,payload,List.append_assoc p,List.cons_append,←List.append_assoc]
  simpa only [polarity,Bool.false_xor] using
    visit a (r.length-1) (lead (slots (p++b::s) r)++p) false b (s++r.map (!·))
      _ (2+p.length) (slots (p++b::s) r)
      (by simp [slots];omega) (by rw [List.length_append];omega) f

theorem east (a : Bool) (l p : Word) (b : Bool) (s : Word) :
    let r := p++b::s
    let n := slots l r
    let u := lead n++(l++p.map (!·))
    Visit a (machine a l r) (startWord a l r) (laneAt (r.length-1) u (s.map (!·)))
      (2+(l.length+p.length)) n true b (release u) := by
  dsimp only
  have f := syntaxAt true b (2+(l.length+p.length)) (startWord a l (p++b::s))
    (control a++input l p) (field true s) (by
      rw [List.length_append,show (control a).length=8 by rfl,Slant.size]
      exact show 8+4*(l.length+p.length)=4*(2+(l.length+p.length)) by omega) (by
      rw [startWord,input,input,fieldJoin];simp only [List.append_assoc])
  rw [machine,payload,List.map_append,List.map_cons,←List.append_assoc l,←List.append_assoc]
  simpa only [polarity,Bool.true_xor] using
    visit a ((p++b::s).length-1) (lead (slots l (p++b::s))++(l++p.map (!·))) true b (s.map (!·))
      _ (2+(l.length+p.length)) (slots l (p++b::s))
      (by simp [slots]) (by rw [List.length_append];omega) f

end Rule30.Penta.Slant.Lever
