import Rule30.PentaTwistRead

/-! All data commands follow the twelve-command control, in order.
The last visit to each slot uses the same timing as Slant. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (position crossing)
open HiddenTile.Balance.Socket (panel Sends)
open Lever (Visit landing)
set_option Elab.async false

def slots (l r : Word) := 3+(l.length+r.length)
def payload (l r : Word) := lead (slots l r)++(l++r.map (!·))
def machine (x y : Bool) (l r : Word) := board x y r.length (payload l r)

theorem visit {src : Row} {a : Bool} (h0 : Sends src a) (k : Nat) (u : Word) (x b : Bool) (v : Word)
    (w : Word) (i n : Nat) (l : i<n) (d : (lead n).length≤u.length)
    (e : SourceAt w i (Slant.frame x b) (report x b)) :
    Visit (!a) (panel src k (u++polarity x b::v)) w (laneAt k u v) i n x b (release u) := by
  let z := panel src k (u++polarity x b::v)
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
    exact (sampled h0 _ _ _ _ _ lt q (h q f)).trans
      (Slant.sample _ _ _ _ _ lt q (h q f)).symm
  have raw : Slant.heads z j x i=Slant.frame x b := by
    rw [Slant.heads,p _ (by omega) _ (by cases x <;> simp [rawAt] <;> omega)]
    exact (Slant.originals k u x b v (command x i) (by unfold release at g;omega) (initialPhase _ _)).1
  have packed (t : Nat) (c : t≤release u) (s : t%17=issue x) :
      read (run z t) (j+↑t) (outAt x)=Slant.triple x b ∧
        label z j x t=b ∧ emitted z j x t=report x b := by
    obtain ⟨o,r,_,_⟩ := Slant.issued k u x b v t (by unfold release at c;omega) s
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
    have q := trigger h0 k u (polarity x b::v) s
    rw [show ((!a)=false)=(a=true) by cases a <;> decide]
    rwa [List.length_append,List.length_cons,show
      position k (u.length+(v.length+1)) u.length=laneAt k u v+8280 by
      unfold laneAt position
      rw [show u.length+1+v.length=u.length+(v.length+1) by omega];omega] at q
  erw [raw,d2]
  exact e

theorem west (c d : Bool) (p : Word) (b : Bool) (s r : Word) :
    let l := p++b::s
    let n := slots l r
    let u := lead n++p
    Visit (!(c ^^ d)) (machine c d l r) (startWord c d l r) (laneAt (r.length) u (s++r.map (!·)))
      (3+p.length) n false b (release u) := by
  dsimp only
  have f := syntaxAt false b (3+p.length) (startWord c d (p++b::s) r)
    (control c d++field false p) (field false s++field true r) (by
      rw [List.length_append,show (control c d).length=12 by rfl,width];omega) (by
      rw [startWord,input,fieldJoin];simp only [List.append_assoc])
  rw [machine,board,payload,List.append_assoc p,List.cons_append,←List.append_assoc]
  simpa only [polarity,Bool.false_xor] using
    visit (sends c d) (r.length) (lead (slots (p++b::s) r)++p) false b (s++r.map (!·))
      _ (3+p.length) (slots (p++b::s) r)
      (by simp [slots];omega) (by rw [List.length_append];omega) f

theorem east (c d : Bool) (l p : Word) (b : Bool) (s : Word) :
    let r := p++b::s
    let n := slots l r
    let u := lead n++(l++p.map (!·))
    Visit (!(c ^^ d)) (machine c d l r) (startWord c d l r) (laneAt (r.length) u (s.map (!·)))
      (3+(l.length+p.length)) n true b (release u) := by
  dsimp only
  have f := syntaxAt true b (3+(l.length+p.length)) (startWord c d l (p++b::s))
    (control c d++input l p) (field true s) (by
      rw [List.length_append,show (control c d).length=12 by rfl,Slant.size]
      exact show 12+4*(l.length+p.length)=4*(3+(l.length+p.length)) by omega) (by
      rw [startWord,input,input,fieldJoin];simp only [List.append_assoc])
  rw [machine,board,payload,List.map_append,List.map_cons,←List.append_assoc l,←List.append_assoc]
  simpa only [polarity,Bool.true_xor] using
    visit (sends c d) ((p++b::s).length) (lead (slots l (p++b::s))++(l++p.map (!·))) true b (s.map (!·))
      _ (3+(l.length+p.length)) (slots l (p++b::s))
      (by simp [slots]) (by rw [List.length_append];omega) f

end Rule30.Penta.Slant.Twist
