import Rule30.LampStopOctaveSupply
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-!
A temporal return of the entire western program occurs with a
spatial displacement. Left permutivity gives eventual spatial
periodicity of the initial western stock. All eight initial states
see exactly the same stock and the same pair of periodic tails.
-/
namespace Rule30.LampStop.Octave.Stock
set_option maxRecDepth 6000
open HiddenTile.Birch (Exterior)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i
def bound (k : Nat) := 4776*k+2^(7104*k)

variable {f : Feed} {n p a d : Nat}

theorem Repeats.close (h : Repeats f n p) (s : Fin 8)
    (i : Int) (l : i≤ -1-4776*↑(n+p:Nat)) :
    right (start f s) (3552*(n+p)) i=right (start f s) (3552*n) (i+↑(4776*p:Nat)) := by
  have u := (returns f s (n+p)).2 (i+↑(3552*(n+p):Nat)) (by omega)
  have w := (returns f s n).2 (i+↑(4776*p:Nat)+↑(3552*n:Nat)) (by omega)
  have e : ∀k,f (n+p+k)=f (n+k) := by
    intro k
    rw [show n+p+k=n+k+p by omega,h.2 _ (by omega)]
  have z := sameStock (c:=1224*↑p) e
    (show i+↑(3552*(n+p):Nat)< -(1224*↑(n+p:Nat)) by omega)
  rw [show -(1224*↑(n+p:Nat))+1224*↑p= -(1224*↑n) by omega,
    show i+↑(3552*(n+p):Nat)+1224*↑p=i+↑(4776*p:Nat)+↑(3552*n:Nat) by omega] at z
  exact u.trans (z.trans w.symm)

theorem Repeats.period (h : Repeats f n p) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ Exterior (stock f 0 0) a d := by
  have b := h.1
  have g := determines (d:=4776*p) (by omega) (t:=3552*(n+p)) (s:=3552*n)
    (by omega) (h.close 0)
  obtain ⟨a,d,m,u,w⟩ := g.repeats
  rw [show 2*(3552*(n+p))=7104*(n+p) by omega] at u
  refine ⟨4776*(n+p)+a,d,m,by unfold bound;omega,?_⟩
  intro k
  have e := w (-1-↑(4776*(n+p)+a+k:Nat)) (by omega)
  rw [start,launch,launch,if_pos (by omega),if_pos (by omega)] at e
  rw [show (-1:Int)-↑(4776*(n+p)+a+k+d:Nat)= -1-↑(4776*(n+p)+a+k:Nat)-↑d by omega]
  exact e

theorem Repeats.common (h : Repeats f n p) :
    ∃a d,0<d ∧ a+d≤bound (n+p) ∧ ∀s : Fin 8,
      Exterior (start f s) a d ∧
      (∀r,305≤r → start f s r=false) ∧
      ∀k,At (run (start f s) (3552*k)) f k (-(1224*↑k)) (state f 0 s k) := by
  obtain ⟨a,d,l,u,e⟩ := h.period
  refine ⟨a,d,l,u,fun s => ⟨?_,fun r h => silent _ 0 s _ (by omega),returns f s⟩⟩
  intro k
  rw [start,launch,launch,if_pos (by omega),if_pos (by omega),e]

def input (w : List Bool) : Fin 8 :=
  ⟨4*(w.headD false).toNat+2*(w.tail.headD false).toNat+(w.tail.tail.headD false).toNat,by
    cases w.headD false <;> cases w.tail.headD false <;>
      cases w.tail.tail.headD false <;> decide⟩

def code (f : Feed) (a d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn fun i : Fin d => stock f 0 0 (-1-↑(a+i.val)),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+305) =>
    if i.val<a then stock f 0 0 (-↑a+↑i.val)
    else (cap (input w)).testBit (i.val-a)

theorem coded (l : 0<d) (e : Exterior (stock f 0 0) a d) (w : List Bool) :
    (code f a d l).row w=start f (input w) := by
  funext i
  by_cases u : i<0
  · rw [start,launch,if_pos u,Encoding.row]
    simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  by_cases v : i<305
  · rw [start,launch,if_neg u,Encoding.row]
    simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
      show (i- -↑a).toNat-a=(i-0).toNat by omega]
  rw [start,silent _ _ _ _ (by omega),Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp only [Period.read,List.length_cons,List.length_nil,Nat.zero_add,Nat.mod_one]
  rfl

theorem Repeats.encoded (h : Repeats f n p) :
    ∃c : Encoding,∀w k,
    At (run (c.row w) (3552*k)) f k (-(1224*↑k)) (state f 0 (input w) k) := by
  obtain ⟨a,d,l,_,e⟩ := h.period
  exact ⟨code f a d l,fun w k => by rw [coded l e];exact returns _ _ _⟩

end Rule30.LampStop.Octave.Stock
