import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-! Six rational anchors, their fifteen secants and forty-five intersections of
disjoint secants. Integer determinants, incidence masks and projective cross
products certify the 51-point arrangement. -/
namespace H2SixAnchorCert
abbrev Point := Int × Int × Int
def determinant (a b c : Point) : Int :=
 a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def points : List (Point × Nat) := [
((75,25,1),31),
((70,46,1),481),
((60,7,1),3618),
((85,65,1),12868),
((28,78,1),21640),
((29,37,1),26896),
((-11805,-5839,-163),513),
((31980,-26536,317),1025),
((14205,-2881,167),2049),
((36425,39455,566),4097),
((3175,2645,47),8193),
((2215,21977,92),16385),
((335,467,-1),66),
((-17255,-7316,-206),130),
((-6535,-3487,-67),258),
((-42575,-24635,-407),4098),
((-125,-85,-1),8194),
((6455,-5969,211),16386),
((480,1645,1),36),
((7861,3944,100),132),
((12531,7499,155),260),
((13284,-1589,199),1028),
((753,-13,11),2052),
((-1501,6371,-45),16388),
((158190,80540,2363),40),
((-53665,-31965,-844),72),
((76059,56459,1298),264),
((-284085,-123535,-4051),520),
((64851,-47599,233),2056),
((8185,7535,153),8200),
((20820,8785,319),48),
((-30095,-15635,-527),80),
((-26453,-3884,-242),144),
((-3630,-1415,-53),528),
((-70332,-45871,-1441),1040),
((-52205,15535,43),4112),
((-177490,-158080,-2353),4128),
((-4990,-4025,-68),8224),
((14530,-45256,449),16416),
((87740,39756,1673),1088),
((50095,19123,1039),2112),
((-9515,1473,-317),16448),
((-121555,-68108,-1618),640),
((22309,-30308,-134),2176),
((3227,2806,53),8320),
((-166905,-102593,-2153),768),
((-143652,-129532,-3199),1280),
((-62809,-29809,-523),4352),
((-33955,64397,-1083),16896),
((7528,7679,174),9216),
((-34141,118079,1307),6144)]
def certificate : Bool :=
 points.all (fun p => p.1.2.2 != 0) &&
 ((List.range 51).all fun i => (List.range i).all fun j => (List.range j).all fun k =>
   let a := points[i]!
   let b := points[j]!
   let c := points[k]!
   determinant a.1 b.1 c.1 != 0 || (a.2 &&& b.2 &&& c.2) != 0)
def secants : List Point := [(-21,-5,1700),(6,-5,-325),(-4,1,275),(-53,-47,5150),(-6,-23,1025),(39,-10,-2270),(-19,15,640),(-16,-21,2086),(9,-41,1256),(-58,25,3305),(-71,-32,4484),(-30,-31,2017),(-13,-57,4810),(1,-2,45),(41,1,-1226)]
def incidenceCertificate : Bool :=
 points.all fun p => secants.zipIdx.all fun entry =>
  let l := entry.1
  ((l.1*p.1.1+l.2.1*p.1.2.1+l.2.2*p.1.2.2 == 0) ==
    ((p.2 &&& (2^entry.2)) != 0))
def anchors : List Point :=
 [(75,25,1),(70,46,1),(60,7,1),(85,65,1),(28,78,1),(29,37,1)]

def edges : List (Nat × Nat) :=
 (List.range 6).flatMap fun i => ((List.range 6).filter (fun j => i < j)).map (i, ·)

def cross (a b : Point) : Point :=
 (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)

def sameProjective (a b : Point) : Bool :=
 cross a b == (0,0,0)

def disjoint (a b : Nat × Nat) : Bool :=
 a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

def intersectionPairs : List (Nat × Nat) :=
 (List.range 15).flatMap fun i =>
   ((List.range 15).filter (fun j => i < j && disjoint edges[i]! edges[j]!)).map (i, ·)

def expectedPoints : List (Point × Nat) :=
 (anchors.zipIdx.map fun a =>
   (a.1, ((edges.zipIdx.filter fun e => e.1.1 == a.2 || e.1.2 == a.2).map
     fun e => 2^e.2).sum)) ++
 (intersectionPairs.map fun e => (cross secants[e.1]! secants[e.2]!,2^e.1+2^e.2))

def representationCertificate : Bool :=
 anchors.length == 6 && edges.length == 15 && intersectionPairs.length == 45 &&
 points.length == 51 && expectedPoints.length == 51 &&
 (edges.zipIdx.all fun e => sameProjective secants[e.2]!
   (cross anchors[e.1.1]! anchors[e.1.2]!)) &&
 ((points.zip expectedPoints).all fun p =>
   sameProjective p.1.1 p.2.1 && p.1.2 == p.2.2 &&
   p.2.1 != (0,0,0)) &&
 ((List.range 51).all fun i => (List.range i).all fun j =>
   !sameProjective points[i]!.1 points[j]!.1)

theorem representation_checked : representationCertificate = true := by decide

theorem incidences_checked : incidenceCertificate = true := by decide
theorem checked : certificate = true := by decide
end H2SixAnchorCert
#print axioms H2SixAnchorCert.checked

#print axioms H2SixAnchorCert.incidences_checked

#print axioms H2SixAnchorCert.representation_checked
