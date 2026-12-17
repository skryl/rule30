import Rule30.BobbinLogicMemorySteer

/-! Set up the two four-sweep packet histories behind any common
prefix. The final corrections take care of every change to the
entrance history, leaving known flanks around the selected word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Action (act below inv)
open Drift (Sends)
set_option Elab.async false

def endcap (p : Digit) : Tape := [p,p+2]

def inlet (p : Digit) (a w : Tape) : State := ⟨p,a++w++endcap p⟩

theorem prepare (p : Digit) (a s : Tape) :
    ∃r : Tape,r.length=s.length ∧
      act a (p::act (endcap p) r)=(send p a).write::s := by
  let v := endcap p++(send p a).ones
  let r := act (inv s.length v) s
  have e : act v r=s := by
    have g := (Action.inverse v s _ rfl).2
    rw [Action.append] at g;exact g
  refine ⟨r,Action.length ..,?_⟩
  rw [Action.act,←Action.append,e]

theorem close (p d : Digit) (a s c : Tape)
    (g : act a (p::act (endcap p) (act c s))=s++[d]) :
    ∃q l r,∀u v,Sends (s++[d]) u (s++[d]) v →
      turns (inlet p a (u++c)) (s.length+1)=⟨q,l++v++r⟩ := by
  let i := p::act (endcap p) (act c s)
  let z := c++endcap p
  have e : act a i=s++[d] := g
  have b : i.length=s.length+1 := by
    rw [show i=_ from rfl,List.length_cons,Action.length,Action.length]
  let q := d+Action.shift z s
  have k : p::act z (s++[d])=i++[q] := by
    rw [Action.last,show act z s=act (endcap p) (act c s) from Action.append ..];rfl
  refine ⟨q,below a i,below z (s++[d]),?_⟩
  intro u v h
  have f : Sends i a (s++[d]) (below a i) := ⟨e,rfl⟩
  have y := (f.join h).join (show Sends (s++[d]) z (act z (s++[d])) (below z (s++[d])) from
    ⟨rfl,rfl⟩)
  have m := Scale.closes (p:=p) (i:=i) (q:=q) (a:=a++u++z) (by rw [y.1,k])
  rw [b,y.2] at m
  simpa only [inlet,z,List.append_assoc] using m

theorem both (p : Digit) (a : Tape) (h : (send p a).write=1) :
    ∃c q l r q' l' r',∀x y,
      turns (inlet p a (packet x y++c)) 4=⟨q,l++x++r⟩ ∧
      turns (inlet (1+p) a (up (packet x y++c))) 4=⟨q',l'++y++r'⟩ := by
  have h' : (send (1+p) a).write=2 := by
    rw [Affine.endAt] at h ⊢
    exact (show ∀i j : Digit,i+j=1 → 1+i+j=2 by decide) _ _ h
  obtain ⟨r,b,m⟩ := prepare p a [2,3,3]
  obtain ⟨s,g,n⟩ := prepare (1+p) a [2,3,4]
  obtain ⟨c,v,w⟩ := steerThree r s b g
  rw [←v,h] at m
  rw [←w,h'] at n
  obtain ⟨q,l,f,A⟩ := close p 3 a [1,2,3] c m
  obtain ⟨q',l',f',B⟩ := close (1+p) 4 a [2,2,3] (up c) n
  refine ⟨c,q,l,f,q',l',f',?_⟩
  intro x y
  rw [up.append]
  exact ⟨A _ _ (packet.valid x y).1,B _ _ (packet.valid x y).2⟩

theorem compile (p : Digit) (a : Tape) (h : (send p a).write=1) :
    ∃k,∀n,k≤n → ∀x y : State,∃w,
      turns (inlet p a w) n=x ∧ turns (inlet (1+p) a (up w)) n=y := by
  obtain ⟨c,q,l,r,q',l',r',f⟩ := both p a h
  obtain ⟨m,A⟩ := frame q l r
  obtain ⟨j,B⟩ := frame q' l' r'
  refine ⟨4+max m j,?_⟩
  intro n g x y
  obtain ⟨u,b⟩ := A (n-4) (by omega) x
  obtain ⟨v,e⟩ := B (n-4) (by omega) y
  refine ⟨packet u v++c,?_⟩
  rw [show n=4+(n-4) by omega,turns.add,turns.add,(f u v).1,(f u v).2,b,e]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
