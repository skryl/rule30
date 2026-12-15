import Rule30.TwoSixValveSquareSeal

/-!
Rejoin the ordinary dual-predicate observer. The lock initially
contains the edited ray. The final state, including all old taps
through that ray, is reached by unmodified Rule 30 evolution.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Track (Machine Port Pass Valid Move)
open Dual (Encodes)
open Log (Entry address)
variable {m : Nat}

def Recover (s : Board) (j k : Nat) (a : Entry m) (v : Machine m) :=
  ∃ d ds b y, a.2.map Dual.symbol=d::ds ∧ Seal s (address (Ray.ROM.length m) j) k d b ∧
    Pass s b ds y ∧ v=⟨y,a.1,j,a.2.length⟩

variable {s x : Board} {v q : Machine m} {a : Entry m} {b u : Port}
variable {i j k o : Nat} {w xs : List Nat}

theorem Edge.prefix (e : Edge x s i) (h : Log.Holds x o (w++xs)) (l : address o w.length≤i) :
    Prefix s o w := by
  refine ⟨(Log.legal_both.mp h.symbols).1,?_⟩
  intro j g
  have f := h.word j (by simp;omega)
  rw [List.getElem_append_left g] at f
  have t : address o j+2<i := by unfold address at *;omega
  rw [←f,Log.cell,Log.cell,e.old _ (by omega),e.old _ (by omega),e.old _ t]

theorem Recover.unique (e : Recover s j k a v) (h : Recover s j k a q) : v=q := by
  obtain ⟨d,ds,b,y,r,f,t,rfl⟩ := e
  obtain ⟨d',ds',b',y',r',f',t',rfl⟩ := h
  rw [r] at r'
  obtain ⟨rfl,rfl⟩ := List.cons.inj r'
  rw [←Move.unique f f'] at t'
  rw [Pass.unique t t']

theorem pass_kept (h : Valid s b) (g : Pass s b xs u) (l : i<b.width) :
    (s.after u.now).read i=(s.after b.now).read i := by
  induction g with
  | nil => rfl
  | cons t _ ih =>
    obtain ⟨r,y,_⟩ := Move.result h t (by decide)
    rw [ih r (by omega),←Pipe.read h.1,←Pipe.read h.1,Move.kept h t (by decide) l]

theorem Recover.kept (h : Calibrated s) (e : Recover s j k a v)
    (l : i<address (Ray.ROM.length m) j+k) :
    (s.after v.port.now).read i=s.read i := by
  obtain ⟨_,_,_,_,_,f,t,rfl⟩ := e
  obtain ⟨r,y,_⟩ := Move.result (anchored h _) f (by omega)
  simp only [anchor] at y
  exact (pass_kept r t (by omega)).trans (f.kept h l)

theorem resume (h : Calibrated s) (g : Prefix s (Ray.ROM.length m) w)
    (z : Log.valid a) (b : k≤3)
    (p : Pinned s (address (Ray.ROM.length m) w.length) k (Dual.symbol (data a.2 0))) :
    ∃ v, Recover s w.length k a v ∧ Encodes s v a := by
  let d := Dual.symbol (data a.2 0)
  have u : ∃ ds, a.2.map Dual.symbol=d::ds := by
    have t := z.1
    unfold d
    cases e : a.2 with
    | nil => rw [e] at t;exact False.elim (Nat.not_lt_zero _ t)
    | cons => simp [data]
  obtain ⟨ds,y⟩ := u
  obtain ⟨v,f⟩ := close h (address (Ray.ROM.length m) w.length) k d
  have x := f.ready h b (Dual.legal (z.2 0)) g p
  have e : Log.legal (a.2.map Dual.symbol) := Log.digits_legal (Dual.coded_valid z).2
  rw [y] at e
  obtain ⟨r,t,l⟩ := x.send (Log.legal_cons.mp e).2
  exact ⟨⟨r,a.1,w.length,a.2.length⟩,⟨d,ds,v,r,y,f,t,rfl⟩,z,rfl,rfl,w,
    by rw [y];simpa only [List.append_assoc,List.singleton_append] using l,rfl⟩

end Rule30.Two.Six.Valve.Square
